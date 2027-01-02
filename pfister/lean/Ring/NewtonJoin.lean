import Ring.NewtonNear
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Group.Integral
noncomputable section
open MeasureTheory Filter Topology Set
namespace Dust.Spectral
set_option maxHeartbeats 800000
variable {n : ℕ} {K b : Space → ℝ} {C : ℝ}

lemma split_integral (mk : Measurable K) (mb : Measurable b) (x : Space)
    (hi : Integrable (fun y => K (x-y) * b y)) :
    (∫ y, K (x-y) * b y) = (∫ z, nearPart K b x z) + (∫ y, farPart K b x y) := by
  have hr := radial_cont.measurable
  have hf : Integrable (farPart K b x) := by
    refine hi.norm.mono' ?_ (Eventually.of_forall fun y => ?_)
    · unfold farPart
      apply Measurable.aestronglyMeasurable
      exact Measurable.ite (measurableSet_lt (hr.comp (measurable_const.sub measurable_id)) hr)
        measurable_const ((mk.comp (measurable_const.sub measurable_id)).mul mb)
    · unfold farPart
      split_ifs <;> simp; positivity
  rw [← integral_sub_left_eq_self (nearPart K b x) volume x]
  have he : (fun y => nearPart K b x (x-y)) =
      (fun y => K (x-y) * b y - farPart K b x y) := by
    funext y
    simp only [nearPart,farPart,sub_sub_cancel]
    split_ifs <;> simp
  rw [he, integral_sub hi hf, sub_add_cancel]

end Dust.Spectral
