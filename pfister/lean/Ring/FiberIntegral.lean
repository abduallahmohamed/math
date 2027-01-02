import Ring.LapTurnComm
import Mathlib.Analysis.Calculus.ParametricIntegral

noncomputable section
open Dust.Finite MeasureTheory Filter Set
open scoped ContDiff
namespace Dust.Spectral.Spatial

variable {g : XY × ℝ → ℝ}

private lemma fiber_restrict (g : XY × ℝ → ℝ) :
    (fun z => ∫ t : ℝ, g (z,t)) = fun z => ∫ t in Prod.snd '' tsupport g, g (z,t) := by
  funext z
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t ht
  exact image_eq_zero_of_notMem_tsupport fun h => ht ⟨(z,t),h,rfl⟩

theorem fiber_smooth (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ContDiff ℝ ∞ (fun z : XY => ∫ t : ℝ, g (z,t)) ∧
      HasCompactSupport (fun z : XY => ∫ t : ℝ, g (z,t)) := by
  have h : IsCompact (tsupport g) := hc
  constructor
  · rw [fiber_restrict]
    have hk := h.image continuous_snd
    exact ContDiff.parametric_integral (f := fun z t => g (z,t)) hk
      (Subset.refl _) hk.measure_ne_top hg
  apply HasCompactSupport.of_support_subset_isCompact (h.image continuous_fst)
  intro z hz
  by_contra he
  have ht (t : ℝ) : g (z,t) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => he ⟨(z,t),h,rfl⟩
  exact hz (by simp [ht])

theorem fiber_dir (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (v : XY) :
    labelDir v (fun z : XY => ∫ t : ℝ, g (z,t)) =
      fun z => ∫ t : ℝ, fderiv ℝ g (z,t) (v,0) := by
  funext z
  let K := Prod.snd '' tsupport g
  have hk : IsCompact K := (show IsCompact (tsupport g) from hc).image continuous_snd
  have hd := hasFDerivAt_integral_of_contDiffOn (𝕜 := ℝ) (μ := volume)
    (f := fun z t => g (z,t)) (x₀ := z) univ_mem hk hk.measure_ne_top (Subset.refl _)
    (hg.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).contDiffOn
  let D := fun t : ℝ => (fderiv ℝ g (z,t)).comp (ContinuousLinearMap.inl ℝ XY ℝ)
  have he (t : ℝ) : fderiv ℝ (fun y => g (y,t)) z = D t :=
    (((hg.differentiable (by simp)) (z,t)).hasFDerivAt.comp z
      (hasFDerivAt_prodMk_left z t)).fderiv
  have hd' : Continuous D :=
    ((hg.continuous_fderiv (by simp)).comp (continuous_const.prodMk continuous_id)).clm_comp
      continuous_const
  simp_rw [he] at hd
  rw [labelDir,fiber_restrict,hd.fderiv,
    ContinuousLinearMap.integral_apply (hd'.continuousOn.integrableOn_compact hk) v]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t ht
  exact image_eq_zero_of_notMem_tsupport (f := fun p => fderiv ℝ g p (v,0))
    (x := (z,t)) fun h => ht ⟨(z,t),tsupport_fderiv_apply_subset ℝ (v,0) h,rfl⟩

end Dust.Spectral.Spatial
