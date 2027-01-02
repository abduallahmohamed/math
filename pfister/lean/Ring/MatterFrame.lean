import Ring.MeridianFrame
import Ring.SpinFrame

noncomputable section
open Dust.Finite Dust.Clock Dust.RelMotion Matrix Real
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 600000

/-- The geometry inputs R, J, w, V, F are independent of the metric value H. -/
def frameMatter (δ ε t R J w : ℝ) (V : XY) (F H : Tensor) : Tensor :=
  let G := Fᵀ * (H * F)
  let L := √(t/ε)
  let u := F *ᵥ fourVelocity δ R L V G
  let ρ := scaledDensity (perturbed δ G) (gammaAt δ R L V G) R ε J w
  Matrix.of (matterRhs (perturbed δ H) u ρ)

/-- A smooth choice of rotation on the tube. Outside the matter support both
sides of the source identity vanish, so the frame can be cut off there. -/
theorem matter_frame :
    ∃ F : Metric, (∀ i j, ContDiff ℝ ∞ (fun x => F x i j)) ∧
      ∀ {ε : ℝ} {W : XY → XY} {U : Metric}, ε ∈ Set.Ioc (0:ℝ) (1/24) →
        BaselineChart W → AxialMetric U → ∀ x,
        let a := tubeLabel ε W x
        ((rad a ≤ 2 → (F x)ᵀ * (U x * F x) = onRing ε W U a) ∧
        ∀ δ t, spatialMatterRhs δ ε t W U x =
          frameMatter δ ε t (radiusAt ε W a) (areaAt W a) (density a)
            (sectionVelocity W a) (F x) (U x)) := by
  obtain ⟨R,hd,_,hr⟩ := meridian_frame
  let F : Metric := fun x => Matrix.of fun i j => R j i x
  refine ⟨F,fun i j => hd j i,?_⟩
  intro ε W U he hw hu x a
  have rot (ha : rad a ≤ 2) : ∃ θ, spin θ (atMeridian ε W a) = x ∧ F x = spinFrame θ := by
    obtain ⟨h₁,h₂⟩ := tube_window_bounds he hw x ha
    obtain ⟨θ,hθ,hF⟩ := hr x h₁ h₂
    refine ⟨θ,?_,?_⟩
    · unfold a
      rw [meridian_fixed he hw,hθ]
    · ext i j
      exact hF j i
  have hg (ha : rad a ≤ 2) : (F x)ᵀ * (U x * F x) = onRing ε W U a := by
    obtain ⟨θ,hθ,hF⟩ := rot ha
    have h := axial_iff_frame.mp hu θ (atMeridian ε W a)
    rw [hθ] at h
    rw [hF]
    exact h
  refine ⟨hg,?_⟩
  intro δ t
  let G := onRing ε W U a
  let ρ := fun K => scaledDensity (perturbed δ K)
    (gammaAt δ (radiusAt ε W a) (√(t/ε)) (sectionVelocity W a) K)
    (radiusAt ε W a) ε (areaAt W a) (density a)
  let v := fun K => fourVelocity δ (radiusAt ε W a) (√(t/ε)) (sectionVelocity W a) K
  ext i j
  change matterRhs (perturbed δ (U x)) (extendVelocity ε W (ringVelocity δ ε t W U) x)
      (ρ G) i j = matterRhs (perturbed δ (U x)) (F x *ᵥ v ((F x)ᵀ * (U x * F x)))
      (ρ ((F x)ᵀ * (U x * F x))) i j
  by_cases ha : rad a ≤ 1
  · have hb : rad a ≤ 2 := ha.trans (by norm_num)
    obtain ⟨θ,hθ,hF⟩ := rot hb
    have hv := extendVelocity_spin ε W (ringVelocity δ ε t W U) θ (atMeridian ε W a)
    rw [hθ,extendVelocity_base he hw _ ha] at hv
    rw [hg hb,hF,spinFrame_mul,hv]
    rfl
  have hz : density a = 0 := normalizedWeight_spec.1.vacuum _ (le_of_not_ge ha)
  simp [ρ,hz,scaledDensity,matterRhs]

/-- The geometry data can be chosen smooth everywhere, including the axis.
On the support of the density the cutoff is exactly one. -/
theorem matter_frame_smooth {ε : ℝ} {W : XY → XY} (he : ε ∈ Set.Ioc (0:ℝ) (1/24))
    (hw : BaselineChart W) :
    ∃ (R J w : Space → ℝ) (V : Space → XY) (F : Metric),
      ContDiff ℝ ∞ R ∧ ContDiff ℝ ∞ J ∧ ContDiff ℝ ∞ w ∧ ContDiff ℝ ∞ V ∧
      (∀ i j, ContDiff ℝ ∞ (fun x => F x i j)) ∧
      ∀ {U : Metric}, AxialMetric U → ∀ x,
        let a := tubeLabel ε W x
        ((rad a ≤ 1 → R x = radiusAt ε W a ∧ J x = areaAt W a ∧ w x = density a ∧
          V x = sectionVelocity W a ∧ (F x)ᵀ * (U x * F x) = onRing ε W U a) ∧
        ∀ δ t, spatialMatterRhs δ ε t W U x =
          frameMatter δ ε t (R x) (J x) (w x) (V x) (F x) (U x)) := by
  obtain ⟨F,hF,h⟩ := matter_frame
  let C := cutLabel ε W
  let V := fun x => (C (fun a => (sectionVelocity W a).1) x,
    C (fun a => (sectionVelocity W a).2) x)
  have hc {f : XY → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (C f) :=
    cutLabel_smooth he hw (fun _ _ => hf.contDiffAt)
  have hv := sectionVelocity_smooth hw.smooth
  refine ⟨C (radiusAt ε W),C (areaAt W),C density,V,F,hc (radiusAt_smooth hw ε),
    hc (areaAt_smooth hw),hc Dust.Clock.density_smooth,
    (hc hv.fst).prodMk (hc hv.snd),hF,?_⟩
  intro U hu x a
  have hx (f : XY → ℝ) : C f x = velocityCut a * f a := by
    unfold C cutLabel
    rw [undo_section he hw]
    rfl
  have hi (ha : rad a ≤ 1) (f : XY → ℝ) : C f x = f a := by
    rw [hx,velocityCut_one ha,one_mul]
  have heq (ha : rad a ≤ 1) : V x = sectionVelocity W a := by
    unfold V
    rw [hi ha,hi ha]
  obtain ⟨hm,hs⟩ := h he hw hu x
  refine ⟨fun ha => ⟨hi ha _,hi ha _,hi ha _,heq ha,hm (ha.trans (by norm_num))⟩,?_⟩
  intro δ t
  rw [hs]
  by_cases ha : rad a ≤ 1
  · rw [hi ha,hi ha,hi ha,heq ha]
  have hz : density a = 0 := normalizedWeight_spec.1.vacuum _ (le_of_not_ge ha)
  have h0 : C density x = 0 := by rw [hx,hz,mul_zero]
  ext i j
  unfold a at hz
  simp [frameMatter,h0,hz,scaledDensity,matterRhs]

end Dust.Spectral.Spatial
