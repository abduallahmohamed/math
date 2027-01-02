import Ring.LimitPoisson

open MeasureTheory Dust.Finite Dust.Clock Set
namespace Dust.Spectral

/-- The clock density has no negative part. The equality holds for the
totalized integrals without making an integrability claim. -/
theorem force_label (ε : ℝ) (W : XY → XY) (p : XY) (a b : ℝ) :
    signedField W (closedRegion (3/2)) density (radialPart ε a b) (deform W p) =
    ∫ q, density q * Dust.Finite.force ε (radiusAt ε W q) a b
      ((deform W p).1 - (deform W q).1) ((deform W p).2 - (deform W q).2) := by
  have hn (q : XY) : 0 ≤ density q :=
    normalizedWeight_spec.1.nonneg (Real.sqrt_nonneg _)
  have hp : posWeight density = density := funext fun q => max_eq_left (hn q)
  have hz : posWeight (-density) = (fun _ => 0) :=
    funext fun q => max_eq_right (neg_nonpos.mpr (hn q))
  have hs := measurableSet_closedRegion (3/2)
  have ht : Function.support (fun q => density q *
      sample (deform W) (radialPart ε a b) q (deform W p)) ⊆ closedRegion (3/2) := by
    intro q hq
    exact density_support (show q ∈ Function.support density from fun he => hq (by simp [he]))
  rw [signedField, Pi.sub_apply, hp, hz,
    physical_integral hs Dust.Clock.density_smooth.continuous.measurable (fun q _ => hn q),
    physical_integral hs measurable_const (fun _ _ => le_rfl)]
  simp only [zero_mul,integral_zero,sub_zero]
  rw [← integral_indicator hs,indicator_eq_self.mpr ht]
  rfl

end Dust.Spectral
