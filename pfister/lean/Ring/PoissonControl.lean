import Ring.SourceCertificate
noncomputable section
open Dust.Finite Dust.Clock Real Set Filter Topology
open scoped ContDiff
namespace Dust.Spectral
variable {B : Metric} {C : ℝ}

def poissonBound (C : ℝ) (n : ℕ) := C * kernelConstant n / (4 * π)

theorem poisson_weighted (hc : 0 ≤ C) (hb : DecaySource C B) (x : Space) (i j : Index) :
    (1 + radial x) * |poissonMetric B x i j| ≤ poissonBound C 1 := by
  have h := weighted_potential (by decide : 1 ≤ 2) hc radial_cont.measurable.inv
    (hb i j).1.measurable grav_bound (hb i j).2 x
  rw [poissonMetric,abs_div,abs_neg,abs_of_pos (by positivity : 0 < 4 * π),← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by simpa [rawPotential,gravKernel] using h) (by positivity)

theorem poisson_uniform (hc : 0 ≤ C) (hb : DecaySource C B) (x : Space) (i j : Index) :
    |poissonMetric B x i j| ≤ poissonBound C 1 := by
  exact (le_mul_of_one_le_left (abs_nonneg _) (le_add_of_nonneg_right (radius_nn x))).trans
    (poisson_weighted hc hb x i j)

theorem poisson_gradient_weighted (hc : 0 ≤ C) (hb : DecaySource C B) (x : Space)
    (i j : Index) (hs : Differentiable ℝ (fun y => poissonMetric B y i j)) (k : Fin 3) :
    (1 + radial x)^2 * |partialD k.succ (fun y => poissonMetric B y i j) x| ≤
      poissonBound C 2 := by
  rw [poisson_partial hc hb i j hs,abs_div,abs_of_pos (by positivity : 0 < 4 * π),
    ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (weighted_potential le_rfl hc (flux_measurable k)
    (hb i j).1.measurable (newton_flux_bound k) (hb i j).2 x) (by positivity)

theorem poisson_symmetric (hs : ∀ x i j, B x i j = B x j i) (x : Space) (i j : Index) :
    poissonMetric B x i j = poissonMetric B x j i := by
  unfold poissonMetric
  rw [show (fun y => B y i j) = (fun y => B y j i) from funext fun y => hs y i j]

lemma strength_small (A r : ℝ) (hr : 0 < r) : ∀ᶠ d in 𝓝[>] (0:ℝ), d^2 * A ≤ r := by
  have hc : Continuous (fun d : ℝ => d^2 * A) := by fun_prop
  have hl : (0:ℝ)^2 * A < r := by simpa
  exact ((hc.continuousAt.eventually (gt_mem_nhds hl)).mono
    (fun _ hh => hh.le)).filter_mono nhdsWithin_le_nhds

theorem section_uniform : ∃ N : ℝ, ∀ W : XY → XY, BaselineChart W →
    ∀ a ∈ closedRegion 2, (sectionVelocity W a).1^2 + (sectionVelocity W a).2^2 ≤ N := by
  let m (a : XY) := √(speedSq a) * (2 * ‖(-a.2,a.1)‖)
  have hm : Continuous m := speed_smooth.continuous.sqrt.mul (by fun_prop)
  obtain ⟨N,hn⟩ := (compact_closedRegion 2).bddAbove_image hm.continuousOn
  refine ⟨N^2 + N^2,fun W hw a ha => ?_⟩
  have hb : ‖fderiv ℝ (deform W) a‖ ≤ 2 := by
    rw [hw.small.jac]
    have h : ‖fderiv ℝ W a‖ ≤ 1/2 := by simpa using hw.small.bound a
    apply (norm_add_le _ _).trans
    rw [ContinuousLinearMap.norm_id]
    linarith
  have hv : ‖sectionVelocity W a‖ ≤ N := by
    apply le_trans _ (show m a ≤ N from hn (mem_image_of_mem _ ha))
    rw [sectionVelocity,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (((fderiv ℝ (deform W) a).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hb (norm_nonneg _))) (sqrt_nonneg _)
  have hp (v : ℝ) (h : ‖v‖ ≤ N) : v^2 ≤ N^2 := by
    rw [← sq_abs,← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) h _
  exact add_le_add (hp _ ((norm_fst_le _).trans hv)) (hp _ ((norm_snd_le _).trans hv))

end Dust.Spectral
