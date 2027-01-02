import Ring.HalfSlope

open MeasureTheory
namespace Dust.Spectral

/-- Split the potential difference quotient into two integrals, each
centered at its own singularity. The identity also holds at zero step. -/
theorem half_integral {b : Space → ℝ} (x v : Space) (t : ℝ)
    (hi : ∀ u : Space, Integrable (fun y => gravKernel (u-y) * b y))
    (hf : Integrable (fun z => halfSlope v t z * b (x-z)))
    (hg : Integrable (fun z => halfSlope v (-t) z * b (x+t • v-z))) :
    ((∫ y, gravKernel (x+t • v-y) * b y) - (∫ y, gravKernel (x-y) * b y)) / t =
      (∫ z, halfSlope v t z * b (x-z)) + (∫ z, halfSlope v (-t) z * b (x+t • v-z)) := by
  rw [← integral_sub (hi (x+t • v)) (hi x), ← integral_div,
    ← integral_sub_left_eq_self (fun z => halfSlope v t z * b (x-z)) volume x,
    ← integral_sub_left_eq_self (fun z => halfSlope v (-t) z * b (x+t • v-z)) volume (x+t • v),
    ← integral_add (hf.comp_sub_left x) (hg.comp_sub_left (x+t • v))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  rw [sub_sub_cancel, sub_sub_cancel, ← sub_mul, ← div_mul_eq_mul_div,
    ← sub_add_eq_add_sub, halfSlope_split, add_mul]

end Dust.Spectral
