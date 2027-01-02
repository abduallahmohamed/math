import Ring.ReducedPrincipal
import Ring.SpinSum
import Ring.SpinSlots

noncomputable section
namespace Dust.Spectral

private theorem rows_spin {I : Metric} (hi : AxialMetric I) (θ : ℝ) (x : Space) (a b : Index) :
    I x a b = spinSum θ a (fun i => spinSum θ b (fun j => I (spin θ x) i j)) := by
  rw [← axial_iff_frame.mp hi θ x]
  simp only [spinSum,Matrix.mul_apply,Matrix.transpose_apply,spinFrame,Matrix.of_apply]
  exact Finset.sum_congr rfl fun _ _ => congrArg _ (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

private theorem exchange_spin (θ : ℝ) (a b : Index) (f : Index → Index → ℝ) :
    spinSum θ a (fun i => spinSum θ b (fun j => f i j)) =
      spinSum θ b (fun j => spinSum θ a (fun i => f i j)) := by
  simp only [spinSum,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem sum_spin (θ : ℝ) (a : Index) (f : Index → Index → ℝ) :
    (∑ l, spinSum θ a (fun i => f l i)) = spinSum θ a (fun i => ∑ l, f l i) := by
  simp only [spinSum,Finset.mul_sum]
  exact Finset.sum_comm

private theorem spin_times (θ : ℝ) (a : Index) (f : Index → ℝ) (c : ℝ) :
    spinSum θ a f * c = spinSum θ a (fun i => f i * c) := by
  simp only [spinSum,Finset.sum_mul,mul_assoc]

private theorem times_spin (θ : ℝ) (a : Index) (f : Index → ℝ) (c : ℝ) :
    c * spinSum θ a f = spinSum θ a (fun i => c * f i) := by
  simp only [spinSum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem raise_spin {I : Metric} (hi : AxialMetric I) (θ : ℝ) (x : Space)
    (a b c : Index) (L : Index → Index → Index → ℝ) :
    (∑ l, I x a l * spinSum θ l (fun m => spinSum θ b (fun j => spinSum θ c (fun k => L m j k)))) =
      spinSum θ a (fun i => spinSum θ b (fun j => spinSum θ c (fun k =>
        ∑ m, I (spin θ x) i m * L m j k))) := by
  have h (l : Index) : I x a l = spinSum θ l (fun m => spinSum θ a (fun i => I (spin θ x) i m)) :=
    (rows_spin hi θ x a l).trans (exchange_spin θ a l _)
  simp only [h]
  rw [spinSum_dot]
  simp only [spin_times]
  simp only [times_spin,sum_spin]

private theorem contract_spin {I : Metric} (hi : AxialMetric I) (θ : ℝ) (x : Space)
    (c : Index) (L : Index → Index → Index → ℝ) :
    (∑ a, ∑ b, I x a b * spinSum θ a (fun i => spinSum θ b (fun j => spinSum θ c (fun k => L i j k)))) =
      spinSum θ c (fun k => ∑ i, ∑ j, I (spin θ x) i j * L i j k) := by
  have h (i b : Index) := exchange_spin θ i b (fun j l => spinSum θ c (fun k => L j l k))
  have p (a b : Index) : I x a b = spinSum θ b (fun j => spinSum θ a (fun i => I (spin θ x) i j)) :=
    (rows_spin hi θ x a b).trans (exchange_spin θ a b _)
  simp only [p,h,spinSum_dot]
  rw [Finset.sum_comm]
  simp only [spinSum_dot]
  simp only [times_spin,sum_spin]
  exact congrArg (spinSum θ c) (funext fun _ => Finset.sum_comm)

variable {U I : Metric} (ha : AxialMetric U) (hu : ∀ i j, ContDiff ℝ 2 (fun p => U p i j))
  (hi : AxialMetric I) (θ : ℝ) (x : Space)
include ha hu hi

theorem slotGamma_spin (a b c : Index) :
    slotGamma U (I x) a b c x =
      spinSum θ a (fun i => spinSum θ b (fun j => spinSum θ c (fun k =>
        slotGamma U (I (spin θ x)) i j k (spin θ x)))) := by
  simp only [slotGamma,lowerSlot_spin ha hu θ x]
  exact raise_spin hi θ x a b c (fun m j k => lowerSlot U m j k (spin θ x))

theorem slotGauge_spin (c : Index) :
    slotGauge U (I x) c x = spinSum θ c (fun k =>
      slotGauge U (I (spin θ x)) k (spin θ x)) := by
  simp only [slotGauge,gaugeSlot_spin ha hu θ x]
  exact contract_spin hi θ x c (fun i j k => gaugeSlot U i j k (spin θ x))

end Dust.Spectral
