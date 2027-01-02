import Ring.FieldMirror

noncomputable section
open Dust.RelMotion
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 750000

private def flipLinear : Space →L[ℝ] Space :=
  LinearMap.toContinuousLinearMap {
    toFun := flipSpace
    map_add' := by
      intro x y
      funext i
      fin_cases i <;> simp [flipSpace,add_comm]
    map_smul' := by
      intro r x
      funext i
      fin_cases i <;> simp [flipSpace]
  }

private lemma flip_basis (a : Index) :
    flipLinear (spacePart (basis a)) = (-futureSign a) • spacePart (basis a) := by
  change flipSpace _ = _
  funext i
  fin_cases a <;> fin_cases i <;> simp [flipSpace,spacePart,basis,futureSign]

/-- Involutivity also transports failure of differentiability, where Lean's
total derivative is zero on both sides. -/
private lemma signed_partial {f : Space → ℝ} {c : ℝ}
    (hf : ∀ y, f (flipSpace y) = c * f y) (x : Space) (a : Index) :
    partialD a f (flipSpace x) = -(futureSign a * c) * partialD a f x := by
  have he : (fun y => c * (f ∘ flipLinear) y) = f := by
    funext y
    change c * f (flipSpace y) = f y
    rw [← hf,flipSpace_twice]
  have hd (y : Space) (hy : DifferentiableAt ℝ f (flipSpace y)) :
      HasFDerivAt f (c • (fderiv ℝ f (flipSpace y)).comp flipLinear) y := by
    have h := (hy.hasFDerivAt.comp (f := ⇑flipLinear) y flipLinear.hasFDerivAt).const_mul c
    rw [he] at h
    exact h
  unfold partialD
  by_cases h : DifferentiableAt ℝ f x
  · have h' := hd (flipSpace x) (by rwa [flipSpace_twice])
    rw [flipSpace_twice] at h'
    rw [h'.fderiv,smul_apply,ContinuousLinearMap.comp_apply,
      flip_basis,map_smul,smul_eq_mul,smul_eq_mul]
    ring
  have h' : ¬ DifferentiableAt ℝ f (flipSpace x) := fun hh => h (hd x hh).differentiableAt
  rw [fderiv_zero_of_not_differentiableAt h,fderiv_zero_of_not_differentiableAt h']
  simp

variable {U : Metric}

theorem FieldMirror.partial (h : FieldMirror U) (x : Space) (a i j : Index) :
    partialD a (fun y => U y i j) (flipSpace x) =
      -(futureSign a * futureSign i * futureSign j) * partialD a (fun y => U y i j) x := by
  rw [mul_assoc (futureSign a)]
  exact signed_partial (fun y => h.apply y i j) x a

theorem mirror_trace (h : FieldMirror U) (I : Tensor) (i j : Index) (x : Space) :
    metricTraceD2 U (reflectMetric I) i j (flipSpace x) =
      futureSign i * futureSign j * metricTraceD2 U I i j x := by
  simp only [metricTraceD2,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_
  rw [signed_partial (fun y => h.partial y l i j) x a]
  let t := partialD a (partialD l (fun y => U y i j)) x
  change futureSign a * futureSign l * I a l *
    (-(futureSign a * -(futureSign l * futureSign i * futureSign j)) * t) = _
  linear_combination futureSign l ^ 2 * futureSign i * futureSign j * I a l * t * future_sq a +
    futureSign i * futureSign j * I a l * t * future_sq l

end Dust.Spectral.Spatial
