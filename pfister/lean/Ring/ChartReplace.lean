import Ring.FieldAt
noncomputable section
open Dust.Spin Dust.Finite Dust.Clock MeasureTheory Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 430000
variable {s ε : ℝ} {Y : XY → XY}

variable {W : XY → XY} {δ t : ℝ} {U : Metric}

def ChartOK (W : XY → XY) : Prop :=
  Function.Bijective (deform W) ∧ ∀ p, 3 < rad p → W p = 0

theorem chart_ok (hw : BaselineChart W) : ChartOK W :=
  ⟨⟨hw.small.left.injective,hw.small.right.surjective⟩,hw.outside⟩

theorem chart_section (he : ε ∈ Ioc (0:ℝ) (1/24)) (hw : ChartOK W) (x : Space) :
    undo W (sectionAt ε x) = sectionAt ε (revolve ε (undo W) x) := by
  have ho (p : XY) (h : 3 < rad p) : undo W p = p := by
    have hp : deform W p = p := by simp [deform,hw.2 p h]
    simpa only [hp] using (show undo W (deform W p) = p from Function.leftInverse_invFun hw.1.1 p)
  by_cases h : 3 < rad (sectionAt ε x)
  · rw [revolve_fixed he.1 (ho _ h),ho _ h]
  have hi : Function.Injective (undo W) := (Function.rightInverse_invFun hw.1.2).injective
  have hx := scaled_positive he (le_of_not_gt h)
  have hp := scaled_positive he (inside_of_fixed hi ho (le_of_not_gt h))
  obtain ⟨θ,hθ⟩ := section_cylinder he.1 x
  symm
  exact (congrArg (sectionAt ε ∘ revolve ε (undo W)) hθ.symm).trans (by
    rw [Function.comp_apply,revolve_cylinder he.1 _ _ hx,sectionAt_cylinder he.1 _ hp])

theorem chart_germ (h : EqOn W Y (closedRegion 2)) {a : XY} (ha : rad a < 1) :
    deform W =ᶠ[𝓝 a] deform Y := by
  filter_upwards [rad_cont.continuousAt.eventually (gt_mem_nhds
    (show rad a < 2 by linarith))] with b hb
  rw [deform,deform,h (show b ∈ closedRegion 2 from (Real.sqrt_le_iff.mp hb.le).2)]

theorem chart_undo (hw : ChartOK W) (hy : ChartOK Y) (h : EqOn W Y (closedRegion 2))
    {p : XY} (hp : rad (undo W p) < 1) : undo W p = undo Y p := by
  apply hy.1.1
  rw [← (chart_germ h hp).self_of_nhds]
  exact (Function.rightInverse_invFun hw.1.2 p).trans (Function.rightInverse_invFun hy.1.2 p).symm

theorem chart_motion (h : EqOn W Y (closedRegion 2)) (hm : MotionLaw δ ε t W U) :
    MotionLaw δ ε t Y U := by
  intro a ha
  have hg := chart_germ h ha
  have ht {f g : XY → ℝ} (heq : f =ᶠ[𝓝 a] g) : turnD f =ᶠ[𝓝 a] turnD g := by
    filter_upwards [heq.fderiv (𝕜:=ℝ)] with b hb
    rw [turnD,turnD,hb]
  have heq : turnAccel (deform W) a = turnAccel (deform Y) a := by
    exact Prod.ext (ht (ht (hg.fun_comp Prod.fst))).self_of_nhds
      (ht (ht (hg.fun_comp Prod.snd))).self_of_nhds
  have hm' := hm a ha
  simpa only [regularMotion,heq,atMeridian,radiusAt,sectionVelocity,hg.self_of_nhds,
    hg.fderiv_eq (𝕜:=ℝ)] using hm'

end Dust.Spectral.Spatial
