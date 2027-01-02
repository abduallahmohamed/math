import Ring.Field
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring

/-! Conservation of the dust stress tensor in the global stationary chart.
The pointwise result uses no Einstein equation, so it can precede gauge
elimination. In particular it does not divide by the density at the edge. -/
noncomputable section
namespace Dust

theorem partialD_prod {f g : Space → ℝ} {x : Space}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (a : Index) :
    partialD a (fun y => f y * g y) x =
      f x * partialD a g x + g x * partialD a f x := by
  unfold partialD
  rw [fderiv_fun_mul hf hg]
  rfl

namespace Fields
variable (F : Fields)

/-- Contravariant dust stress-energy tensor. -/
def stress (a b : Index) (x : Space) : ℝ := F.rho x * F.u x a * F.u x b

/-- Divergence of a tensor with two upper indices, contracting the first. -/
def divUpper (S : Index → Index → Space → ℝ) (b : Index) (x : Space) : ℝ :=
  ∑ a, (partialD a (S a b) x +
    ∑ c, (F.Γ a a c x * S c b x + F.Γ b a c x * S a c x))

theorem stress_product_rule (x : Space)
    (hr : DifferentiableAt ℝ F.rho x)
    (hu : ∀ a, DifferentiableAt ℝ (fun y => F.u y a) x) (b : Index) :
    F.divUpper F.stress b x =
      F.continuity x * F.u x b + F.rho x * F.acceleration b x := by
  unfold divUpper stress continuity acceleration
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [partialD_prod (hr.fun_mul (hu a)) (hu b), Finset.sum_add_distrib,
    add_mul, mul_add, mul_add, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
  have e₁ : (∑ c, F.Γ a a c x * (F.rho x * F.u x c * F.u x b)) =
      ∑ c, F.Γ a a c x * F.rho x * F.u x c * F.u x b :=
    Finset.sum_congr rfl fun c _ => by ring
  have e₂ : (∑ c, F.Γ b a c x * (F.rho x * F.u x a * F.u x c)) =
      ∑ c, F.rho x * (F.u x a * (F.Γ b a c x * F.u x c)) :=
    Finset.sum_congr rfl fun c _ => by ring
  rw [e₁, e₂]
  ring

theorem stress_conserved (x : Space)
    (hr : DifferentiableAt ℝ F.rho x)
    (hu : ∀ a, DifferentiableAt ℝ (fun y => F.u y a) x)
    (hc : F.continuity x = 0)
    (hf : x ∈ F.support → ∀ b, F.acceleration b x = 0)
    (hn : 0 ≤ F.rho x) (b : Index) :
    F.divUpper F.stress b x = 0 := by
  rw [F.stress_product_rule x hr hu b, hc, zero_mul, zero_add]
  rcases hn.eq_or_lt with h | h
  · rw [← h, zero_mul]
  · rw [hf (subset_closure (show x ∈ {y | 0 < F.rho y} from h)) b, mul_zero]

theorem Equations.stress_conserved (eqs : F.Equations) (x : Space) (b : Index) :
    F.divUpper F.stress b x = 0 :=
  F.stress_conserved x (eqs.smoothDensity.differentiable (by simp) x)
    (fun a => (eqs.smoothVelocity a).differentiable (by simp) x)
    (eqs.conserved x) (eqs.freeFall x) (eqs.positive x) b

/-- Lower both indices with the metric, keeping the contraction order explicit. -/
def lowerBoth (S : Index → Index → Space → ℝ) (i j : Index) (x : Space) : ℝ :=
  ∑ a, F.g x i a * (∑ b, F.g x j b * S a b x)

/-- Metric trace of a tensor with two upper indices. -/
def metricTrace (S : Index → Index → Space → ℝ) (x : Space) : ℝ :=
  ∑ a, ∑ b, F.g x a b * S a b x

def traceReverse (S : Index → Index → Space → ℝ) (i j : Index) (x : Space) : ℝ :=
  F.lowerBoth S i j x - F.g x i j * F.metricTrace S x / 2

theorem lower_stress (i j : Index) (x : Space) :
    F.lowerBoth F.stress i j x =
      F.rho x * (lower (F.g x) (F.u x) i * lower (F.g x) (F.u x) j) := by
  unfold lowerBoth stress lower
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

theorem trace_stress (x : Space) (hn : 0 ≤ F.rho x)
    (hu : x ∈ F.support → pairing (F.g x) (F.u x) (F.u x) = -1) :
    F.metricTrace F.stress x = -F.rho x := by
  have eq : F.metricTrace F.stress x =
      F.rho x * pairing (F.g x) (F.u x) (F.u x) := by
    unfold metricTrace stress pairing
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [eq]
  rcases hn.eq_or_lt with h | h
  · rw [← h, zero_mul, neg_zero]
  · rw [hu (subset_closure (show x ∈ {y | 0 < F.rho y} from h)), mul_neg_one]

/-- Identify the source in the target Ricci equation with the actual
trace reversal of the contravariant tensor whose divergence vanishes. -/
theorem trace_reverse_stress (i j : Index) (x : Space) (hn : 0 ≤ F.rho x)
    (hu : x ∈ F.support → pairing (F.g x) (F.u x) (F.u x) = -1) :
    8 * Real.pi * F.traceReverse F.stress i j x =
      8 * Real.pi * F.rho x *
        (lower (F.g x) (F.u x) i * lower (F.g x) (F.u x) j + F.g x i j / 2) := by
  unfold traceReverse
  rw [F.lower_stress, F.trace_stress x hn hu]
  ring

theorem Equations.ric_trace_reverse (eqs : F.Equations) (x : Space) (i j : Index) :
    F.ric i j x = 8 * Real.pi * F.traceReverse F.stress i j x := by
  rw [F.trace_reverse_stress i j x (eqs.positive x) (eqs.unit x), eqs.einstein]

end Fields
end Dust

#print axioms Dust.Fields.stress_conserved
#print axioms Dust.Fields.Equations.stress_conserved
#print axioms Dust.Fields.trace_reverse_stress
#print axioms Dust.Fields.Equations.ric_trace_reverse
