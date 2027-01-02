import Ring.VariationLimit

/-! Uniformity over bounded pair displacements by three independent directions.
The perturbations may change arbitrarily with thickness. -/
noncomputable section
open MeasureTheory Real Filter Topology Set
namespace Dust.Finite

lemma pair_integrable {ε S a b x z v u w : ℝ}
    (hS : 0 < S) (hR : 0 < S + ε*x) (he : 0 < ε) (hd : 0 < x^2 + z^2) :
    IntegrableOn (variation ε S a b x z v u w) (Ioc (0:ℝ) 1) := by
  have d := force_path_deriv (ε := ε) (a := a) (b := b) (y := 0)
    (S := fun y => S+y*(ε*v)) (X := fun y => x+y*u) (Z := fun y => z+y*w)
    (V := fun _ => v) (U := fun _ => u) (W := fun _ => w)
    (fun y => by simpa using ((hasDerivAt_id' y).mul_const (ε*v)).const_add S)
    (fun y => by simpa using ((hasDerivAt_id' y).mul_const u).const_add x)
    (fun y => by simpa using ((hasDerivAt_id' y).mul_const w).const_add z)
    continuous_const continuous_const continuous_const
    (by simpa using hS) (by simpa using hR) he (by simpa using hd)
  simpa using d.1

lemma pair_linear {ε S a b x z v u w : ℝ}
    (hS : 0 < S) (hR : 0 < S + ε*x) (he : 0 < ε) (hd : 0 < x^2 + z^2) :
    diffForce ε S a b x z v u w = v * diffForce ε S a b x z 1 0 0 +
      u * diffForce ε S a b x z 0 1 0 + w * diffForce ε S a b x z 0 0 1 := by
  have hi (j k l c : ℝ) : IntegrableOn
      (fun t => c * variation ε S a b x z j k l t) (Ioc (0:ℝ) 1) :=
    (pair_integrable hS hR he hd).const_mul c
  have hsum : IntegrableOn (fun t => v * variation ε S a b x z 1 0 0 t +
      u * variation ε S a b x z 0 1 0 t) (Ioc (0:ℝ) 1) := (hi 1 0 0 v).add (hi 0 1 0 u)
  unfold diffForce
  rw [← integral_const_mul, ← integral_const_mul u, ← integral_const_mul w,
    ← integral_add (hi 1 0 0 v) (hi 0 1 0 u),
    ← integral_add hsum (hi 0 0 1 w)]
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  unfold variation halfSep
  ring

private lemma bounded_mul_error {g f : ℝ → ℝ} {c L : ℝ} (hg : ∀ ε, |g ε| ≤ L)
    (hf : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 c)) :
    Tendsto (fun ε => g ε * (f ε - c)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h : Tendsto (fun ε => L * ‖f ε - c‖) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (hf.sub_const c).norm.const_mul L
  apply squeeze_zero_norm _ h
  intro ε
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hg ε) (norm_nonneg _)

theorem pair_uniform {s x z a b L : ℝ} {v u w : ℝ → ℝ}
    (hab : a^2+b^2 ≤ 1) (hd : 0<x^2+z^2)
    (hv : ∀ ε, |v ε| ≤ L) (hu : ∀ ε, |u ε| ≤ L) (hw : ∀ ε, |w ε| ≤ L) :
    Tendsto (fun ε => diffForce ε (1+ε*s) a b x z (v ε) (u ε) (w ε) -
      ((a*u ε+b*w ε)/(x^2+z^2) - 2*(a*x+b*z)*(x*u ε+z*w ε)/(x^2+z^2)^2))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have f (i j k : ℝ) : Tendsto (fun ε => diffForce ε (1+ε*s) a b x z i j k) (𝓝[>] (0:ℝ))
      (𝓝 ((a*j+b*k)/(x^2+z^2) - 2*(a*x+b*z)*(x*j+z*k)/(x^2+z^2)^2)) :=
    variation_limit hab hd
  have h := ((bounded_mul_error hv (f 1 0 0)).add
    (bounded_mul_error hu (f 0 1 0))).add (bounded_mul_error hw (f 0 0 1))
  rw [zero_add, zero_add] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin, radii_eventually s x] with ε he hr
  rw [pair_linear (v := v ε) (u := u ε) (w := w ε)
    (lt_of_lt_of_le (by norm_num) hr.1) (lt_of_lt_of_le (by norm_num) hr.2) he hd]
  ring

end Dust.Finite
#print axioms Dust.Finite.pair_uniform
