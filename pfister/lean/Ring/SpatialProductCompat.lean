import Ring.SpatialWeak

noncomputable section
open MeasureTheory TemperedDistribution
namespace Dust.Spectral.Spatial
variable {s : ℝ}

lemma lower_zero_ae (hs : 3/2 < s) (x : Coeff) :
    (lower (by linarith : 0 ≤ s) x : Domain → ℂ) =ᵐ[volume] sobolevEmbed hs x := by
  apply sobolevEmbed_ae hs
  have he := (represented 0 (lower (by linarith : 0 ≤ s) x) _).mp
    (lower_spec (by linarith : 0 ≤ s) x)
  rwa [besselPotential_zero,ContinuousLinearMap.id_apply] at he

theorem product_compat (hs : 3/2 < s) (a x : Coeff) :
    represent 0 (weakProduct hs a (lower (by linarith : 0 ≤ s) x)) =
      represent s (strongMul hs a x) := by
  refine Eq.trans ?_ (lower_spec (by linarith : 0 ≤ s) (strongMul hs a x))
  apply congrArg (represent 0)
  apply Lp.ext
  refine (weakProduct_ae hs a _).trans (Filter.EventuallyEq.trans ?_
    (lower_zero_ae hs (strongMul hs a x)).symm)
  filter_upwards [lower_zero_ae hs x] with p hp
  rw [hp,strongMul_apply]

end Dust.Spectral.Spatial
