import Ring.PairUniform

noncomputable section
open MeasureTheory Real Set
namespace Dust.Finite

private theorem chord_cos (t : ℝ) : chord t = (1-cos (π*t))/2 := by
  unfold chord
  have h := Real.cos_two_mul' (π/2*t)
  rw [show 2 * (π/2*t) = π*t by ring] at h
  linarith [Real.sin_sq_add_cos_sq (π/2*t)]

variable {ε S x z : ℝ}

private theorem sep_angle (ε S x z t : ℝ) :
    HasDerivAt (sep ε S x z) (2*π*S*(S+ε*x)*sin (π*t)) t := by
  have h : HasDerivAt chord (π*sin (π*t)/2) t := by
    rw [show chord = fun y => (1-cos (π*y))/2 from funext chord_cos]
    convert ((((hasDerivAt_id' t).const_mul π).cos.const_sub 1).div_const 2) using 1
    ring
  convert (h.const_mul (4*S*(S+ε*x))).const_add (ε^2*(x^2+z^2)) using 1
  · rfl
  ring

private def edge (ε S x z t : ℝ) :=
  -(ε^2)*S*sin (π*t)/(sep ε S x z t * √(sep ε S x z t))

private def traceTerm (ε S x z t : ℝ) :=
  ε*component ε S 1 0 x z t + (S+ε*x) *
    (variation ε S 1 0 x z 0 1 0 t + variation ε S 0 1 x z 0 0 1 t)

private theorem edge_deriv {t : ℝ} (hp : 0 < sep ε S x z t) :
    HasDerivAt (edge ε S x z) (traceTerm ε S x z t) t := by
  have d := sep_angle ε S x z t
  have sq := sqrt_pos.mpr hp
  have rd : HasDerivAt
      (fun r => sep ε S x z r * √(sep ε S x z r))
      (3*π*S*(S+ε*x)*sin (π*t)*√(sep ε S x z t)) t := by
    convert d.fun_mul (d.sqrt hp.ne') using 1
    field_simp
    rw [sq_sqrt hp.le]
    ring
  have n := ((hasDerivAt_id' t).const_mul π).sin.const_mul (-(ε^2)*S)
  convert n.div rd (mul_pos hp sq).ne' using 1
  · rfl
  unfold traceTerm variation component halfSep
  field_simp
  simp only [sep, chord_cos, Real.sin_sq (π*t)]
  ring

private theorem sep_positive (he : 0<ε) (hs : 0<S) (hr : 0<S+ε*x)
    (hd : 0<x^2+z^2) (t : ℝ) : 0 < sep ε S x z t := by
  unfold sep chord
  exact add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_pos he) hd)
    (mul_nonneg (mul_nonneg (by positivity) hr.le) (sq_nonneg _))

/-- The angular boundary flux vanishes at the two ends of the half-turn. -/
theorem pair_div (he : 0<ε) (hs : 0<S) (hr : 0<S+ε*x) (hd : 0<x^2+z^2) :
    ε*force ε S 1 0 x z + (S+ε*x)*(diffForce ε S 1 0 x z 0 1 0 +
      diffForce ε S 0 1 x z 0 0 1) = 0 := by
  have pos := sep_positive he hs hr hd
  have hc : IntegrableOn (component ε S 1 0 x z) (Ioc (0:ℝ) 1) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
    have den : ∀ t : ℝ, sep ε S x z t * √(sep ε S x z t) ≠ 0 :=
      fun t => (mul_pos (pos t) (sqrt_pos.mpr (pos t))).ne'
    have c : Continuous (sep ε S x z) := by unfold sep chord; fun_prop
    have num : Continuous (fun t => π*ε*(1*(ε*x+2*S*chord t)+0*(ε*z))) := by
      unfold chord
      fun_prop
    exact (num.div (c.mul c.sqrt) den).continuousOn
  have h₁ := pair_integrable (a := 1) (b := 0) (v := 0) (u := 1) (w := 0) hs hr he hd
  have h₂ := pair_integrable (a := 0) (b := 1) (v := 0) (u := 0) (w := 1) hs hr he hd
  have hsum : IntegrableOn (fun t => variation ε S 1 0 x z 0 1 0 t +
      variation ε S 0 1 x z 0 0 1 t) (Ioc (0:ℝ) 1) := h₁.add h₂
  have hi : IntervalIntegrable (traceTerm ε S x z) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact (hc.const_mul ε).add (hsum.const_mul (S+ε*x))
  unfold force diffForce
  rw [← integral_add h₁ h₂, ← integral_const_mul, ← integral_const_mul (S+ε*x),
    ← integral_add (hc.const_mul ε) (hsum.const_mul (S+ε*x))]
  change (∫ t in Ioc (0:ℝ) 1, traceTerm ε S x z t) = 0
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => edge_deriv (pos t)) hi]
  simp [edge]

/-- Equality of the two mixed derivatives away from the source. -/
theorem pair_curl (he : 0<ε) (hs : 0<S) (hr : 0<S+ε*x) (hd : 0<x^2+z^2) :
    diffForce ε S 1 0 x z 0 0 1 = diffForce ε S 0 1 x z 0 1 0 := by
  unfold diffForce
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  have h := sep_positive he hs hr hd t
  have sq := sqrt_pos.mpr h
  unfold variation halfSep component
  field_simp
  ring

end Dust.Finite
#print axioms Dust.Finite.pair_div
#print axioms Dust.Finite.pair_curl
