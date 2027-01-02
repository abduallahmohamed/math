import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.RCLike.Basic

open MeasureTheory Metric Set Filter Topology
namespace Dust.Spectral

/-- A continuous candidate derivative is determined by any separating family
of bounded linear measurements. Integrate on the segment before using separation
so the measurements do not need a uniform lower bound. -/
theorem testing_deriv {E F ι G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : ι → F →L[ℝ] G) (sep : ∀ z, (∀ i, L i z = 0) → z = 0)
    {U : Set E} (ho : IsOpen U) {f : E → F} {D : E → E →L[ℝ] F}
    (hc : ContinuousOn D U)
    (hd : ∀ i x, x ∈ U → HasFDerivAt (L i ∘ f) ((L i).comp (D x)) x)
    {x : E} (hx : x ∈ U) : HasFDerivAt f (D x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hpos
  have hcont : ContinuousAt D x := hc.continuousAt (ho.mem_nhds hx)
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (ho.mem_nhds hx) (hcont.preimage_mem_nhds (ball_mem_nhds (D x) hpos)))
  filter_upwards [ball_mem_nhds (0:E) hδ] with h hh
  let γ := fun t : ℝ => x + t • h
  have near (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) : γ t ∈ U ∧ ‖D (γ t) - D x‖ < c := by
    rw [← dist_eq_norm]
    apply hball
    rw [uIcc_of_le zero_le_one] at ht
    simp only [γ, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt (mem_ball_zero_iff.mp hh)
  let G := fun t => D (γ t) h
  have hG : ContinuousOn G (uIcc (0:ℝ) 1) := by
    have hγ : Continuous γ := by unfold γ; fun_prop
    exact (hc.comp hγ.continuousOn (fun t ht => (near t ht).1)).clm_apply continuousOn_const
  have hI : IntervalIntegrable G volume 0 1 := hG.intervalIntegrable
  have hftc : (∫ t in (0:ℝ)..1, G t) = f (x+h) - f x := by
    apply sub_eq_zero.mp
    apply sep
    intro i
    rw [map_sub, ← (L i).intervalIntegral_comp_comm hI]
    have test : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt ((L i ∘ f) ∘ γ) (L i (G t)) t := by
      intro t ht
      have dγ : HasDerivAt γ h t := by
        simpa [γ] using ((hasDerivAt_id' t).smul_const h).const_add x
      exact (hd i (γ t) (near t ht).1).comp_hasDerivAt t dγ
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt test
      (((L i).continuous.comp_continuousOn hG).intervalIntegrable)]
    simp [γ]
  have hb : ‖∫ t in (0:ℝ)..1, G t - D x h‖ ≤ c * ‖h‖ * |(1:ℝ) - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    exact ((D (γ t) - D x).le_opNorm h).trans
      (mul_le_mul_of_nonneg_right (near t (uIoc_subset_uIcc ht)).2.le (norm_nonneg _))
  rw [intervalIntegral.integral_sub hI intervalIntegrable_const, hftc,
    intervalIntegral.integral_const] at hb
  simpa using hb

end Dust.Spectral
#print axioms Dust.Spectral.testing_deriv
