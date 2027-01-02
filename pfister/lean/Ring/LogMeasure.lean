import Ring.DiskPoisson

noncomputable section
open MeasureTheory Real Set Filter Topology
namespace Dust.Finite
variable {L M : ℝ} {f : ℝ × ℝ → ℝ}
  {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
  {Y : α → ℝ × ℝ}

def flatX (x z : ℝ) := x/(x^2+z^2)
def flatZ (x z : ℝ) := z/(x^2+z^2)

theorem disk_log (hL : 0 < L) (hm : 0 ≤ M)
    (hy : Measurable Y) (hf : ContDiff ℝ 1 f)
    (hu : ∀ p, ‖fderiv ℝ f p (1,0)‖ ≤ M) (hv : ∀ p, ‖fderiv ℝ f p (0,1)‖ ≤ M)
    (hz : ∀ i, ∀ p : ℝ × ℝ, L^2 ≤ (p.1-(Y i).1)^2 + (p.2-(Y i).2)^2 → f p = 0) :
    (∫ p, ∫ i, testPair flatX flatZ (Y i) f p ∂μ) = -(2*π*∫ i, f (Y i) ∂μ) ∧
    (∫ p, ∫ i, testPair flatZ (fun x z => -flatX x z) (Y i) f p ∂μ) = 0 := by
  have d (v : ℝ × ℝ) : StronglyMeasurable
      (fun p : α × (ℝ × ℝ) => fderiv ℝ f p.2 v) :=
    ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).stronglyMeasurable.comp_measurable
      measurable_snd
  have X : StronglyMeasurable (fun p : α × (ℝ × ℝ) =>
      flatX (p.2.1-(Y p.1).1) (p.2.2-(Y p.1).2)) := by
    apply Measurable.stronglyMeasurable
    unfold flatX
    fun_prop
  have Z : StronglyMeasurable (fun p : α × (ℝ × ℝ) =>
      flatZ (p.2.1-(Y p.1).1) (p.2.2-(Y p.1).2)) := by
    apply Measurable.stronglyMeasurable
    unfold flatZ
    fun_prop
  constructor
  · have h := measure_source (μ := μ) (U := fun _ => flatX) (V := fun _ => flatZ)
      hL zero_le_one hm (fun _ => log_source L) hf hu hv hz
      ((X.mul (d (1,0))).add (Z.mul (d (0,1))))
    rw [one_mul] at h
    exact h
  have h := measure_source (μ := μ)
    (U := fun _ => flatZ) (V := fun _ x z => -flatX x z)
    hL zero_le_one hm (fun _ => log_curl L) hf hu hv hz
    ((Z.mul (d (1,0))).add (X.neg.mul (d (0,1))))
  rw [zero_mul,mul_zero,neg_zero] at h
  exact h
end Dust.Finite
#print axioms Dust.Finite.disk_log
