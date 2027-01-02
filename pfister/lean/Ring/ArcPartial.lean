import Ring.ArcTube
noncomputable section
open Dust.Finite Dust.Clock Set Filter Topology
namespace Dust.Spectral

lemma arc_partial {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (F : Z → XY → XY) (h : ContDiff ℝ 1 (Function.uncurry F)) :
    Continuous (fun p : Z × XY => fderiv ℝ (F p.1) p.2) := by
  let I := ContinuousLinearMap.inr ℝ Z XY
  have he (p : Z × XY) : fderiv ℝ (F p.1) p.2 =
      (fderiv ℝ (Function.uncurry F) p).comp I := by
    have hp : HasFDerivAt (fun y : XY => (p.1,y)) I p.2 :=
      (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
    exact (((h.differentiable (by norm_num) p).hasFDerivAt).comp p.2 hp).fderiv
  simp_rw [he]
  exact (h.continuous_fderiv (by norm_num)).clm_comp continuous_const

abbrev CollarRadius := ↥(Icc (7/4:ℝ) 2)
abbrev CollarKey := CollarRadius × ArcTime
def arcLabel (k : CollarKey) := turnXY k.2.val (k.1.val,0)

lemma arc_label_cont : Continuous arcLabel := by unfold arcLabel turnXY; fun_prop

lemma arc_label_mem (k : CollarKey) :
    arcLabel k ∈ closedRegion 2 ∧ 3/2 < rad (arcLabel k) := by
  have hr := k.1.property
  have hp : 0 < k.1.val := by linarith [hr.1]
  refine ⟨turned_mem (show k.1.val ∈ Ioc (0:ℝ) 2 from ⟨hp,hr.2⟩) _,?_⟩
  rw [arcLabel,rad_turnXY]
  simpa [rad,Real.sqrt_sq hp.le] using (show 3/2 < k.1.val by linarith [hr.1])
end Dust.Spectral
