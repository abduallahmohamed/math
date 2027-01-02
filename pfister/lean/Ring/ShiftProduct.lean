import Ring.PhysicalWeak
import Mathlib.Analysis.Calculus.ParametricIntegral
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ContDiff BoundedContinuousFunction
namespace Dust.Spectral
set_option maxHeartbeats 1000000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {f g : Space → ℝ}
theorem shift_product_deriv (hf : ContDiff ℝ 1 f) (hg : Continuous g)
    (hs : HasCompactSupport f ∨ HasCompactSupport g) (v : Space) :
    HasDerivAt (fun t : ℝ => ∫ x, f (x + t • v) * g x)
      (∫ x, fderiv ℝ f x v * g x) 0 := by
  let F := fun (t : ℝ) (x : Space) => f (x + t • v) * g x
  let G := fun (t : ℝ) (x : Space) => fderiv ℝ f (x + t • v) v * g x
  let I : Set ℝ := Icc (-1) 1
  have hi : IsCompact I := isCompact_Icc
  have hK : ∃ K : Set Space, IsCompact K ∧ ∀ t ∈ I, ∀ x ∉ K, G t x = 0 := by
    rcases hs with h | h
    · let a := fun p : Space × ℝ => p.1 - p.2 • v
      have ha : Continuous a := by unfold a; fun_prop
      refine ⟨_, ((h.fderiv_apply ℝ v).isCompact.prod hi).image ha, ?_⟩
      intro t ht x hx
      have hn : x + t • v ∉ tsupport (fun z => fderiv ℝ f z v) := by
        intro hh
        exact hx ⟨(x+t • v,t),⟨hh,ht⟩,add_sub_cancel_right _ _⟩
      exact mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hn) _
    · refine ⟨_,h.isCompact,?_⟩
      intro t _ x hx
      exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport hx)
  obtain ⟨K,hk,hz⟩ := hK
  have hG : Continuous (fun p : ℝ × Space => G p.1 p.2) := by
    have := hf.continuous_fderiv one_ne_zero
    unfold G
    fun_prop
  obtain ⟨C,hC⟩ := (hi.prod hk).exists_bound_of_continuousOn hG.continuousOn
  have hF : Integrable (F 0) := by
    simp only [F,zero_smul,add_zero]
    apply (hf.continuous.mul hg).integrable_of_hasCompactSupport
    exact hs.elim (fun h => h.mul_right) (fun h => h.mul_left)
  have hd : HasDerivAt (fun t => ∫ x, F t x) (∫ x, G 0 x) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
      (bound := K.indicator (fun _ => C)) (s := I)
      (Icc_mem_nhds (by norm_num) (by norm_num)) ?_ hF ?_ ?_ ?_ ?_).2
    · filter_upwards with t
      exact ((hf.continuous.comp (continuous_id.add continuous_const)).mul hg).aestronglyMeasurable
    · exact (hG.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · filter_upwards with x
      intro t ht
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx]
        exact hC (t,x) ⟨ht,hx⟩
      rw [indicator_of_notMem hx,hz t ht x hx,norm_zero]
    · exact (integrableOn_const hk.measure_lt_top.ne).integrable_indicator hk.measurableSet
    · filter_upwards with x
      intro t _
      have h : HasDerivAt (fun r : ℝ => x + r • v) v t := by
        simpa using ((hasDerivAt_id' t).smul_const v).const_add x
      exact (((hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t h).mul_const (g x))
  simpa only [F,G,zero_smul,add_zero] using hd

end Dust.Spectral
