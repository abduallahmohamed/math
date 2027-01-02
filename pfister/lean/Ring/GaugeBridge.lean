import Ring.ReducedRic

/-! The contracted Bianchi identity and stress conservation imply a
homogeneous divergence equation for the trace-adjusted gauge correction. -/
noncomputable section
namespace Dust.Fields
open scoped Matrix
variable (F : Fields)
abbrev Components := Index → Index → Space → ℝ

def raiseBoth (R : Components) (a b : Index) (x : Space) : ℝ :=
  ∑ i, F.gi x a i * (∑ j, F.gi x b j * R i j x)

def traceLift (R : Components) (a b : Index) (x : Space) : ℝ :=
  F.raiseBoth R a b x - F.gi x b a * F.metricTrace (F.raiseBoth R) x / 2

def gaugeCorrection (i j : Index) (x : Space) : ℝ :=
  (F.gaugeDerivative i j x + F.gaugeDerivative j i x) / 2

lemma inv_contract {x : Space} (hi : F.g x * F.gi x = 1) (a : Index) (v : Vec) :
    (∑ i, F.gi x a i * (∑ j, F.g x i j * v j)) = v a := by
  have h := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl Index)).mp hi
  change (F.gi x *ᵥ (F.g x *ᵥ v)) a = _
  rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]

lemma raise_lower {x : Space} (hi : F.g x * F.gi x = 1) (S : Components) (a b : Index) :
    F.raiseBoth (F.lowerBoth S) a b x = S a b x := by
  unfold raiseBoth lowerBoth
  have h (i : Index) :
      (∑ j, F.gi x b j * (∑ c, F.g x i c * (∑ d, F.g x j d * S c d x))) =
        ∑ c, F.g x i c * S c b x := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp_rw [mul_left_comm (F.gi x b _) (F.g x i c), ← Finset.mul_sum]
    rw [F.inv_contract hi b (fun d => S c d x)]
  simp_rw [h]
  exact F.inv_contract hi a (fun c => S c b x)

lemma raise_reverse {x : Space} (hi : F.g x * F.gi x = 1) (S : Components) (a b : Index) :
    F.raiseBoth (F.traceReverse S) a b x = S a b x - F.gi x b a * F.metricTrace S x / 2 := by
  have h : (∑ i, F.gi x a i * (∑ j, F.gi x b j * F.g x i j)) = F.gi x b a := by
    simp_rw [mul_comm (F.gi x b _) (F.g x _ _)]
    exact F.inv_contract hi a (fun j => F.gi x b j)
  rw [← F.raise_lower hi S a b, ← h]
  simp only [raiseBoth,traceReverse,mul_sub,Finset.sum_sub_distrib,div_eq_mul_inv,
    ← mul_assoc,← Finset.sum_mul]

lemma traceLift_reverse {x : Space} (hi : F.g x * F.gi x = 1) (S : Components) (a b : Index) :
    F.traceLift (F.traceReverse S) a b x = S a b x := by
  have ht : (∑ i, ∑ j, F.g x i j * F.gi x j i) = 4 := by
    simp only [← Matrix.mul_apply, hi, Matrix.one_apply, ite_true]
    norm_num [Index]
  have hh : F.metricTrace (F.raiseBoth (F.traceReverse S)) x =
      F.metricTrace S x - 4 * F.metricTrace S x / 2 := by
    rw [← ht]
    simp only [metricTrace,F.raise_reverse hi,mul_sub,Finset.sum_sub_distrib,
      div_eq_mul_inv,← mul_assoc,← Finset.sum_mul]
  rw [traceLift,hh,F.raise_reverse hi]
  ring

lemma traceLift_affine (R S : Components) (k : ℝ) (a b : Index) (x : Space) :
    F.traceLift (fun i j y => k * R i j y + S i j y) a b x =
      k * F.traceLift R a b x + F.traceLift S a b x := by
  have hr (i j : Index) :
      F.raiseBoth (fun u v y => k * R u v y + S u v y) i j x =
        k * F.raiseBoth R i j x + F.raiseBoth S i j x := by
    simp only [raiseBoth,Finset.mul_sum,mul_add,Finset.sum_add_distrib,
      mul_left_comm _ k]
  have ht : F.metricTrace (F.raiseBoth (fun u v y => k * R u v y + S u v y)) x =
      k * F.metricTrace (F.raiseBoth R) x + F.metricTrace (F.raiseBoth S) x := by
    simp only [metricTrace,hr,Finset.mul_sum,mul_add,Finset.sum_add_distrib,
      mul_left_comm _ k]
  unfold traceLift
  rw [ht,hr]
  ring

lemma divUpper_affine (R S : Components) (k : ℝ) (b : Index) (x : Space)
    (hr : ∀ a, DifferentiableAt ℝ (R a b) x)
    (hs : ∀ a, DifferentiableAt ℝ (S a b) x) :
    F.divUpper (fun i j y => k * R i j y + S i j y) b x =
      k * F.divUpper R b x + F.divUpper S b x := by
  have hd (a : Index) :
      partialD a (fun y => k * R a b y + S a b y) x =
        k * partialD a (R a b) x + partialD a (S a b) x := by
    have h : DifferentiableAt ℝ (fun _ : Space => k) x := differentiableAt_const _
    unfold partialD
    rw [fderiv_fun_add (h.fun_mul (hr a)) (hs a), fderiv_fun_mul h (hr a)]
    simp
  unfold divUpper
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hd,mul_add,Finset.mul_sum]
  have he : (∑ c, (F.Γ a a c x * (k * R c b x + S c b x) +
      F.Γ b a c x * (k * R a c x + S a c x))) =
      (∑ c, k * (F.Γ a a c x * R c b x + F.Γ b a c x * R a c x)) +
      ∑ c, (F.Γ a a c x * S c b x + F.Γ b a c x * S a c x) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => by ring
  rw [he]
  ring

theorem einstein_split (hi : ∀ x, F.g x * F.gi x = 1)
    (hr : ∀ x i j, F.reducedRic i j x = 8 * Real.pi * F.traceReverse F.stress i j x) :
    F.traceLift F.ric = fun a b x =>
      8 * Real.pi * F.stress a b x + F.traceLift F.gaugeCorrection a b x := by
  have he : F.ric = fun i j x =>
      8 * Real.pi * F.traceReverse F.stress i j x + F.gaugeCorrection i j x := by
    funext i j x
    exact (sub_eq_iff_eq_add.mp (hr x i j))
  funext a b x
  rw [he,F.traceLift_affine,F.traceLift_reverse (hi x)]

/-- The exact divergence form prior to commuting the covariant derivatives.
Bianchi is required for the metric alone. No vanishing of the gauge vector
or unreduced Einstein equation is used. -/
theorem gauge_divergence (hi : ∀ x, F.g x * F.gi x = 1)
    (hr : ∀ x i j, F.reducedRic i j x = 8 * Real.pi * F.traceReverse F.stress i j x)
    (x : Space) (b : Index)
    (hB : F.divUpper (F.traceLift F.ric) b x = 0)
    (hT : F.divUpper F.stress b x = 0)
    (hd : ∀ a, DifferentiableAt ℝ (F.stress a b) x)
    (hg : ∀ a, DifferentiableAt ℝ (F.traceLift F.gaugeCorrection a b) x) :
    F.divUpper (F.traceLift F.gaugeCorrection) b x = 0 := by
  rw [F.einstein_split hi hr, F.divUpper_affine _ _ _ b x hd hg, hT, mul_zero, zero_add] at hB
  exact hB

/-- Dust specialization using only the matter equations, including at a
vacuum boundary. In particular the hypotheses do not include Fields.Equations. -/
theorem gauge_divergence_of_dust (hi : ∀ x, F.g x * F.gi x = 1)
    (hr : ∀ x i j, F.reducedRic i j x = 8 * Real.pi * F.traceReverse F.stress i j x)
    (hB : ∀ x b, F.divUpper (F.traceLift F.ric) b x = 0)
    (hg : ∀ a b, Differentiable ℝ (F.traceLift F.gaugeCorrection a b))
    (hd : Differentiable ℝ F.rho)
    (hu : ∀ a, Differentiable ℝ (fun x => F.u x a))
    (hc : ∀ x, F.continuity x = 0)
    (hf : ∀ x ∈ F.support, ∀ a, F.acceleration a x = 0)
    (hn : ∀ x, 0 ≤ F.rho x) (x : Space) (b : Index) :
    F.divUpper (F.traceLift F.gaugeCorrection) b x = 0 :=
  F.gauge_divergence hi hr x b (hB x b)
    (F.stress_conserved x (hd x) (fun a => hu a x) (hc x) (hf x) (hn x) b)
    (fun a => ((hd x).fun_mul (hu a x)).fun_mul (hu b x)) (fun a => hg a b x)

end Dust.Fields
