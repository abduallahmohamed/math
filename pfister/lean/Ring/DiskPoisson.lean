import Ring.DustMeasure

noncomputable section
open MeasureTheory Real Set Filter Topology
namespace Dust.Finite
variable {L M ε : ℝ} {f : ℝ × ℝ → ℝ}
  {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
  {Y : α → ℝ × ℝ}

def srcRadius (ε : ℝ) (Y : α → ℝ × ℝ) (i : α) := 1+ε*(Y i).1

lemma label_force_meas (hy : Measurable Y) (a b ε : ℝ) :
    StronglyMeasurable (fun p : α × (ℝ × ℝ) =>
      force ε (srcRadius ε Y p.1) a b (p.2.1-(Y p.1).1) (p.2.2-(Y p.1).2)) := by
  let K := fun p : α × (ℝ × ℝ) =>
    component ε (srcRadius ε Y p.1) a b (p.2.1-(Y p.1).1) (p.2.2-(Y p.1).2)
  have h : Measurable (Function.uncurry K) := by
    unfold Function.uncurry K component srcRadius sep chord
    fun_prop
  exact h.stronglyMeasurable.integral_prod_right (ν := volume.restrict (Ioc (0:ℝ) 1))

theorem disk_poisson (hL : 0 < L) (he : 0 < ε) (hm : 0 ≤ M)
    (hy : Measurable Y) (hs : ∀ i, 1/2 ≤ srcRadius ε Y i)
    (hr : ∀ i x z, (x,z) ∈ puncture L →
      1/2 ≤ srcRadius ε Y i+ε*x ∧ srcRadius ε Y i+ε*x ≤ 2)
    (hf : ContDiff ℝ 1 f)
    (hu : ∀ p, ‖fderiv ℝ f p (1,0)‖ ≤ M) (hv : ∀ p, ‖fderiv ℝ f p (0,1)‖ ≤ M)
    (hz : ∀ i, ∀ p : ℝ × ℝ, L^2 ≤ (p.1-(Y i).1)^2 + (p.2-(Y i).2)^2 → f p = 0) :
    (∫ p, ∫ i, testPair (weightX ε (srcRadius ε Y i)) (weightZ ε (srcRadius ε Y i))
      (Y i) f p ∂μ) = -(2*π*∫ i, f (Y i) ∂μ) ∧
    (∫ p, ∫ i, testPair (force ε (srcRadius ε Y i) 0 1)
      (fun x z => -force ε (srcRadius ε Y i) 1 0 x z) (Y i) f p ∂μ) = 0 := by
  have d (v : ℝ × ℝ) : StronglyMeasurable
      (fun p : α × (ℝ × ℝ) => fderiv ℝ f p.2 v) :=
    ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).stronglyMeasurable.comp_measurable
      measurable_snd
  have w : StronglyMeasurable (fun p : α × (ℝ × ℝ) =>
      srcRadius ε Y p.1 + ε*(p.2.1-(Y p.1).1)) := by
    apply Measurable.stronglyMeasurable
    unfold srcRadius
    fun_prop
  have X := label_force_meas hy 1 0 ε
  have Z := label_force_meas hy 0 1 ε
  constructor
  · have h := measure_source (μ := μ)
      (U := fun i => weightX ε (srcRadius ε Y i)) (V := fun i => weightZ ε (srcRadius ε Y i))
      hL (by positivity) hm (fun i => ring_source he (hs i) (hr i)) hf hu hv hz
      (((w.mul X).mul (d (1,0))).add ((w.mul Z).mul (d (0,1))))
    rw [one_mul] at h
    exact h
  have h := measure_source (μ := μ)
    (U := fun i => force ε (srcRadius ε Y i) 0 1)
    (V := fun i x z => -force ε (srcRadius ε Y i) 1 0 x z)
    hL (by positivity) hm (fun i => curl_source he (hs i) (hr i)) hf hu hv hz
    ((Z.mul (d (1,0))).add (X.neg.mul (d (0,1))))
  rw [zero_mul,mul_zero,neg_zero] at h
  exact h
end Dust.Finite
#print axioms Dust.Finite.disk_poisson
