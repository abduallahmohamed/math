import Ring.PointSource
import Mathlib.Analysis.Calculus.ContDiff.Defs
noncomputable section
open Real Metric Set Filter Topology
namespace Dust.Finite

/-- Continuously differentiable functions vanishing on the boundary give probes.
The sup norm on the product makes the closed ball a compact bounding square. -/
theorem smooth_probe {L : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hz : ∀ t : ℝ, f (L*cos t,L*sin t) = 0) :
    ∃ M, 0 ≤ M ∧ Probe L M (fun x z => f (x,z))
      (fun x z => fderiv ℝ f (x,z) (1,0))
      (fun x z => fderiv ℝ f (x,z) (0,1)) := by
  have dc (v : ℝ × ℝ) : Continuous (fun p => fderiv ℝ f p v) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hc := hf.continuous.prodMk ((dc (1,0)).prodMk (dc (0,1)))
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : ℝ × ℝ) L).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max 0 M, le_max_left _ _, ⟨hf.continuous.continuousOn, (dc (1,0)).continuousOn,
    (dc (0,1)).continuousOn, ?_⟩, hf.continuous.continuousAt, ?_, hz⟩
  · intro X Z U W hx hz' _ _ r _
    have d := ((hf.differentiable (by simp)) (X r,Z r)).hasFDerivAt.comp_hasDerivAt r
      ((hx r).prodMk (hz' r))
    have hvec : (U r, W r) = U r • ((1,0) : ℝ × ℝ) + W r • ((0,1) : ℝ × ℝ) := by
      ext <;> simp
    rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm (U r),
      mul_comm (W r)] at d
    exact d
  · intro r hr t
    have h : (r*cos t,r*sin t) ∈ closedBall (0 : ℝ × ℝ) L := by
      rw [mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
      simp only [norm_eq_abs, abs_mul, abs_of_pos hr.1]
      exact ⟨(mul_le_of_le_one_right hr.1.le (abs_cos_le_one t)).trans hr.2,
        (mul_le_of_le_one_right hr.1.le (abs_sin_le_one t)).trans hr.2⟩
    have hb := (hM _ h).trans (le_max_right 0 M)
    simp only [Prod.norm_def, max_le_iff] at hb
    exact hb

end Dust.Finite
#print axioms Dust.Finite.smooth_probe
