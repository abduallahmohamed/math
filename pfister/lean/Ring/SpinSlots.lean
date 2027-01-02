import Ring.SpinJet
import Ring.SpinSum
import Ring.GaugeLower
import Ring.MetricCalculus

noncomputable section
namespace Dust.Spectral

private lemma swap_slots (θ : ℝ) (a b : Index) (f : Index → Index → ℝ) :
    spinSum θ a (fun i => spinSum θ b (fun j => f i j)) =
      spinSum θ b (fun j => spinSum θ a (fun i => f i j)) := by
  simp only [spinSum, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

private lemma slots_sub (θ : ℝ) (a : Index) (f g : Index → ℝ) :
    spinSum θ a (fun i => f i - g i) = spinSum θ a f - spinSum θ a g := by
  simp only [spinSum, mul_sub, Finset.sum_sub_distrib]

private lemma slots_add (θ : ℝ) (a : Index) (f g : Index → ℝ) :
    spinSum θ a (fun i => f i + g i) = spinSum θ a f + spinSum θ a g := by
  simp only [spinSum, mul_add, Finset.sum_add_distrib]

private lemma slots_half (θ : ℝ) (a : Index) (f : Index → ℝ) :
    spinSum θ a (fun i => f i / 2) = spinSum θ a f / 2 := by
  simp only [spinSum, ← mul_div_assoc, Finset.sum_div]

variable {U : Metric} (ha : AxialMetric U)
  (hu : ∀ i j, ContDiff ℝ 2 (fun p => U p i j)) (θ : ℝ) (x : Space) (a b c : Index)
include ha hu

private lemma first_slot :
    metricD U a b c x = spinSum θ a (fun i => spinSum θ b (fun j =>
      spinSum θ c (fun k => metricD U i j k (spin θ x)))) := by
  simpa only [metricD, spinSum, Finset.mul_sum] using (spin_jet_one ha hu θ x a b c).symm

private lemma second_slot :
    metricD U b a c x = spinSum θ a (fun i => spinSum θ b (fun j =>
      spinSum θ c (fun k => metricD U j i k (spin θ x)))) := by
  rw [swap_slots θ a b]
  exact first_slot ha hu θ x b a c

private lemma third_slot :
    metricD U c a b x = spinSum θ a (fun i => spinSum θ b (fun j =>
      spinSum θ c (fun k => metricD U k i j (spin θ x)))) := by
  rw [first_slot ha hu θ x c a b,swap_slots θ c a]
  exact congrArg (spinSum θ a) (funext fun _ => swap_slots θ c b _)

theorem lowerSlot_spin :
    lowerSlot U a b c x = spinSum θ a (fun i => spinSum θ b (fun j =>
      spinSum θ c (fun k => lowerSlot U i j k (spin θ x)))) := by
  simp only [lowerSlot, slots_half, slots_sub, slots_add]
  rw [second_slot ha hu θ x a b c,third_slot ha hu θ x a b c,first_slot ha hu θ x a b c]

theorem gaugeSlot_spin :
    gaugeSlot U a b c x = spinSum θ a (fun i => spinSum θ b (fun j =>
      spinSum θ c (fun k => gaugeSlot U i j k (spin θ x)))) := by
  simp only [gaugeSlot, slots_half, slots_sub]
  exact congrArg₂ (fun p q : ℝ => p - q / 2) (first_slot ha hu θ x a b c)
    (third_slot ha hu θ x a b c)

end Dust.Spectral
