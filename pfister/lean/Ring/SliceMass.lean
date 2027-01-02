import Ring.MeridianMass
noncomputable section
open Dust.Finite Dust.Clock Real Set MeasureTheory
namespace Dust.Spectral

theorem slice_mass {ε : ℝ} (he : ε ∈ Ioc (0:ℝ) (1/24)) {W : XY → XY}
    (hw : BaselineChart W) {ρ : XY → ℝ} (hv : ∀ a, 1 ≤ rad a → ρ a = 0)
    {k : Space → ℝ} {K : XY → ℝ} (hk : ∀ a, rad a < 1 → k (atMeridian ε W a) = K a) :
    (∫ p in {p : XY | 0 < p.1}, p.1 *
      (spatialDensity ε (revolve ε (undo W)) ρ ![p.1,0,p.2] * k ![p.1,0,p.2])) =
    ∫ a, ρ a * (K a * (1 + ε * (deform W a).1) * ε^2 * (fderiv ℝ (deform W) a).det) := by
  rw [← integral_indicator (measurableSet_lt measurable_const measurable_fst),
    meridian_integral hw he.1]
  apply integral_congr_ae
  filter_upwards with a
  have ha : meridian ε W a = (1 + ε * (deform W a).1, ε * (deform W a).2) := by
    ext <;> simp [meridian]
  rw [ha]
  by_cases hp : 0 < 1 + ε * (deform W a).1
  · rw [indicator_of_mem (show (1 + ε * (deform W a).1, ε * (deform W a).2) ∈
        {p : XY | 0 < p.1} from hp)]
    change _ * ((1 + ε * (deform W a).1) *
      (ρ (sectionAt ε (revolve ε (undo W) (atMeridian ε W a))) * k (atMeridian ε W a))) = _
    rw [meridian_label hw he hp]
    rcases lt_or_ge (rad a) 1 with h|h
    · rw [hk a h]
      ring
    · simp [hv a h]
  · have h : 1 ≤ rad a := le_of_not_gt fun h => hp (meridian_positive hw he (by linarith))
    rw [indicator_of_notMem (show (1 + ε * (deform W a).1, ε * (deform W a).2) ∉
      {p : XY | 0 < p.1} from hp),hv a h,mul_zero,zero_mul]
end Dust.Spectral
