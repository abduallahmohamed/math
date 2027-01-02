import Ring.ArcPartial
import Ring.ArcChain
import Ring.ArcClock
import Ring.ArcEval
noncomputable section
open Dust.Finite Dust.Clock Set Filter Topology
namespace Dust.Spectral
set_option maxHeartbeats 560000
set_option synthInstance.maxSize 4096
variable {a : ℝ}

def arcDerivative (e t : ℝ) (u : XY → XY) (k : CollarKey) : ArcMatrix :=
  fderiv ℝ (collarAccel e t k.1.val u) (deform u (arcLabel k))

lemma arc_radius (r : CollarRadius) : r.val ∈ Ioc (3/2:ℝ) 2 :=
  ⟨by linarith [r.property.1],r.property.2⟩

lemma arc_jacobians (h : 1 < a) (ha : 1 < a-2) :
    Continuous (fun p : (motionGraph h × ℝ) × CollarKey =>
      fderiv ℝ (deform (vectorValue h (positionPart h p.1))) (arcLabel p.2)) ∧
    Continuous (fun p : (motionGraph h × ℝ) × CollarKey =>
      fderiv ℝ (fun y : XY => (speedSq (p.2.1.val,0))⁻¹ •
        (speedSq y • (vectorValue h p.1.1.val.2 y - y))) (arcLabel p.2)) := by
  have hd := arc_eval h ha
  have hs : ContDiff ℝ 1 speedSq := speed_smooth.of_le (by simp)
  constructor
  · have hd' : ContDiff ℝ 1 (fun p : DiskVector h × XY => p.2 + vectorValue h p.1 p.2) :=
      contDiff_snd.add hd
    have hj := arc_partial (fun v => deform (vectorValue h v)) hd'
    have hw : Continuous (fun p : (motionGraph h × ℝ) × CollarKey =>
        (positionPart h p.1,arcLabel p.2)) :=
      ((positionPart h).continuous.comp continuous_fst).prodMk (arc_label_cont.comp continuous_snd)
    have hJ := hj.comp hw
    simp only [Function.comp_def] at hJ
    exact hJ
  · let F := fun q : ℝ × DiskVector h => fun y : XY =>
      (speedSq (q.1,0))⁻¹ • (speedSq y • (vectorValue h q.2 y - y))
    have hf : ContDiff ℝ 1 (Function.uncurry F) :=
      ((hs.comp (contDiff_fst.fst.prodMk contDiff_const)).inv
        (fun _ => (clock_positive _).ne')).smul ((hs.comp contDiff_snd).smul
          ((hd.comp (contDiff_fst.snd.prodMk contDiff_snd)).sub contDiff_snd))
    have hw := (show Continuous
      (fun p : (motionGraph h × ℝ) × CollarKey => (p.2.1.val,p.1.1.val.2)) by
        fun_prop).prodMk (arc_label_cont.comp continuous_snd)
    have hJ := (arc_partial F hf).comp hw
    simp only [Function.comp_def,F] at hJ
    exact hJ

theorem arc_estimate (h : 1 < a) (ha : 1 < a-2) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ z in 𝓝 (0 : motionGraph h × ℝ), ∀ e ∈ Ioc (0:ℝ) (1/24),
      let u := vectorValue h (positionPart h z)
      NewtonBalance e u z.2 → ∀ k : CollarKey, ∀ v : XY,
        ‖arcDerivative e z.2 u k v - (vacuumODE k.2.val (v,0)).2‖ ≤ δ * ‖v‖ := by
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
  filter_upwards [arc_tube B C hb hc h0 hd] with z hz
  intro e he u hm k v
  have hvac : C 0 k v = (vacuumODE k.2.val (v,0)).2 := by
    change fderiv ℝ (fun y : XY => (speedSq (k.1.val,0))⁻¹ •
      (speedSq y • (vectorValue h 0 y - y))) (arcLabel k) v = _
    simp only [hv,Pi.zero_apply,zero_sub]
    exact arc_clock (arc_radius k.1) _ _
  rw [← hvac]
  exact hz k _ (arc_chain hm he (vector_finite h 2 ha _)
    (vector_finite h 1 (by norm_num; linarith) z.1.val.2) (graph_turnD ha z.1)
    (arc_label_mem k).1 (arc_label_mem k).2) v
end Dust.Spectral
