import Ring.OrbitKick
noncomputable section
open Dust.Finite Dust.Clock Set Filter Topology Real
open scoped ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
variable {u : XY → XY} {F : ℝ → OrbitState → OrbitState}

variable {a : ℝ}

def OrbitControl (h : 1 < a) (δ : ℝ) (z : motionGraph h × ℝ) (E : ArcMatrix) : Prop :=
  ∀ k : CollarKey, ∀ L : OrbitState →L[ℝ] OrbitState,
    (∀ v, (L v).1 = v.2) →
    let D := (ContinuousLinearMap.snd ℝ XY XY).comp L
    (D.comp (ContinuousLinearMap.inl ℝ XY XY)).comp
        (fderiv ℝ (deform (vectorValue h (positionPart h z))) (arcLabel k)) =
      fderiv ℝ (fun y : XY => (speedSq (k.1.val,0))⁻¹ •
        (speedSq y • (vectorValue h z.1.val.2 y - y))) (arcLabel k) - E →
    ‖D.comp (ContinuousLinearMap.inr ℝ XY XY)‖ ≤ δ/2 →
    ∀ v : OrbitState, ‖L v - vacuumODE k.2.val v‖ ≤ δ * ‖v‖

private theorem tube_adjust {Z K : Type} [TopologicalSpace Z] [Zero Z]
    [TopologicalSpace K] [CompactSpace K]
    (B C : Z → K → ArcMatrix)
    (hb : Continuous (Function.uncurry B)) (hc : Continuous (Function.uncurry C))
    (h0 : ∀ k, B 0 k = 1) {δ : ℝ} (hd : 0 < δ) :
    ∃ T ∈ 𝓝 (0 : Z), ∃ S ∈ 𝓝 (0 : ArcMatrix), ∀ z ∈ T, ∀ E ∈ S,
      ∀ k, ∀ A : ArcMatrix, A.comp (B z k) = C z k - E →
        ∀ v : XY, ‖A v - C 0 k v‖ ≤ δ * ‖v‖ := by
  have hx : Continuous (fun p : (Z × ArcMatrix) × K => (p.1.1,p.2)) :=
    continuous_fst.fst.prodMk continuous_snd
  have H := arc_tube (Z := Z × ArcMatrix) (K := K)
    (fun q => B q.1) (fun q k => C q.1 k - q.2)
    (hb.comp hx) ((hc.comp hx).sub continuous_fst.snd) h0 hd
  obtain ⟨T,hT,S,hS,hTS⟩ := mem_nhds_prod_iff.mp H
  refine ⟨T,hT,S,hS,?_⟩
  intro z hz E he k A ha v
  have hh := hTS (show (z,E) ∈ T ×ˢ S from ⟨hz,he⟩) k A ha v
  change ‖A v - (C 0 k - 0) v‖ ≤ _ at hh
  rwa [sub_zero] at hh

theorem kick_tube (h : 1 < a) (ha : 1 < a-2) {δ : ℝ} (hd : 0 < δ) :
    ∃ T ∈ 𝓝 (0 : motionGraph h × ℝ), ∃ S ∈ 𝓝 (0 : ArcMatrix),
      ∀ z ∈ T, ∀ E ∈ S, OrbitControl h δ z E := by
  let B := fun (z : motionGraph h × ℝ) (k : CollarKey) =>
    fderiv ℝ (deform (vectorValue h (positionPart h z))) (arcLabel k)
  let C := fun (z : motionGraph h × ℝ) (k : CollarKey) =>
    fderiv ℝ (fun y : XY => (speedSq (k.1.val,0))⁻¹ •
      (speedSq y • (vectorValue h z.1.val.2 y - y))) (arcLabel k)
  have hv : vectorValue h 0 = 0 := by funext x; simp [vectorValue,diskValue]
  have h0 (k : CollarKey) : B 0 k = 1 := by
    have hi : deform 0 = id := by funext x; simp [deform]
    simp [B,hv,hi]; rfl
  obtain ⟨hb,hc⟩ := arc_jacobians h ha
  obtain ⟨T,hT,S,hS,hTS⟩ := tube_adjust B C hb hc h0 (half_pos hd)
  refine ⟨T,hT,S,hS,?_⟩
  intro z hz E he k L hL D hD hA v
  have hB := hTS z hz E he k _ hD v.1
  have hvac : C 0 k v.1 = (vacuumODE k.2.val v).2 := by
    change fderiv ℝ (fun y : XY => (speedSq (k.1.val,0))⁻¹ •
      (speedSq y • (vectorValue h 0 y - y))) (arcLabel k) v.1 = _
    simp only [hv,Pi.zero_apply,zero_sub]
    exact arc_clock (arc_radius k.1) _ _
  change ‖D (v.1,0) - C 0 k v.1‖ ≤ δ/2 * ‖v.1‖ at hB
  rw [hvac] at hB
  have hV : ‖D (0,v.2)‖ ≤ δ/2 * ‖v.2‖ :=
    ((D.comp (ContinuousLinearMap.inr ℝ XY XY)).le_opNorm v.2).trans
      (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
  rw [Prod.norm_def,Prod.fst_sub,hL]
  change max ‖v.2 - v.2‖ ‖D v - (vacuumODE k.2.val v).2‖ ≤ _
  rw [sub_self,norm_zero,max_eq_right (norm_nonneg _)]
  have hv' : D v = D (v.1,0) + D (0,v.2) := by rw [← map_add]; simp
  rw [hv',add_sub_right_comm]
  refine (norm_add_le _ _).trans ((add_le_add hB hV).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_left (norm_fst_le v) hd.le,
    mul_le_mul_of_nonneg_left (norm_snd_le v) hd.le]

end Dust.Spectral
