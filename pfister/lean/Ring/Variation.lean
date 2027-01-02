import Ring.Finite

/-! First variation of the Newtonian angular force at nonzero thickness.
The variables S, x, z move with derivatives εv, u, w, respectively.
The estimate is uniform in angle and does not require u or w to be
bounded independently of the particle separation. -/

noncomputable section
open Real
namespace Dust.Finite

def halfSep (ε S x z v u w t : ℝ) :=
  ε^2 * (x*u+z*w) + 2*ε*(v*(S+ε*x)+S*(v+u))*chord t

def variation (ε S a b x z v u w t : ℝ) :=
  π*ε*(a*(ε*u+2*ε*v*chord t)+b*(ε*w))/(sep ε S x z t * √(sep ε S x z t)) -
  component ε S a b x z t * (3*halfSep ε S x z v u w t / sep ε S x z t)

section Derivatives
variable {ε a b y v u w t : ℝ} {S X Z : ℝ → ℝ}

theorem sep_deriv (hs : HasDerivAt S (ε*v) y)
    (hx : HasDerivAt X u y) (hz : HasDerivAt Z w y) :
    HasDerivAt (fun r => sep ε (S r) (X r) (Z r) t)
      (2 * halfSep ε (S y) (X y) (Z y) v u w t) y := by
  have d := (((hx.pow 2).add (hz.pow 2)).const_mul (ε^2)).add
    (((hs.const_mul 4).mul (hs.add (hx.const_mul ε))).mul_const (chord t))
  convert d using 1
  · rfl
  · unfold halfSep
    norm_num
    ring

theorem component_deriv (hs : HasDerivAt S (ε*v) y)
    (hx : HasDerivAt X u y) (hz : HasDerivAt Z w y)
    (hp : 0 < sep ε (S y) (X y) (Z y) t) :
    HasDerivAt (fun r => component ε (S r) a b (X r) (Z r) t)
      (variation ε (S y) a b (X y) (Z y) v u w t) y := by
  have d := sep_deriv (t := t) hs hx hz
  have sq := sqrt_pos.mpr hp
  have rd : HasDerivAt
      (fun r => sep ε (S r) (X r) (Z r) t * √(sep ε (S r) (X r) (Z r) t))
      (3 * halfSep ε (S y) (X y) (Z y) v u w t * √(sep ε (S y) (X y) (Z y) t)) y := by
    convert d.fun_mul (d.sqrt hp.ne') using 1
    field_simp
    rw [sq_sqrt hp.le]
    ring
  have n := ((((hx.const_mul ε).add ((hs.const_mul 2).mul_const (chord t))).const_mul a).add
    ((hz.const_mul ε).const_mul b)).const_mul (π*ε)
  convert n.div rd (mul_pos hp sq).ne' using 1
  · rfl
  · unfold variation component
    simp only [Pi.add_apply]
    field_simp
end Derivatives

section Bounds
variable {ε S a b x z t v u w L : ℝ}

private lemma halfSep_bound
    (hp : 0 < sep ε S x z t) (hl : 0 ≤ L)
    (hs : |S| ≤ 2) (hr : |S+ε*x| ≤ 2)
    (hc : chord t ≤ sep ε S x z t) (hc' : chord t ≤ √(sep ε S x z t))
    (hx : |ε*x| ≤ √(sep ε S x z t)) (hz : |ε*z| ≤ √(sep ε S x z t))
    (hv : |ε*v| ≤ L)
    (hu : |ε*u| ≤ L * √(sep ε S x z t))
    (hw : |ε*w| ≤ L * √(sep ε S x z t)) :
    |halfSep ε S x z v u w t| ≤ 14 * L * sep ε S x z t := by
  let D := sep ε S x z t
  have pc : 0 ≤ chord t := sq_nonneg _
  have f : |ε*x*(ε*u)| ≤ L * D := by
    rw [abs_mul]
    calc
      _ ≤ √D * (L * √D) := mul_le_mul hx hu (abs_nonneg _) (sqrt_nonneg _)
      _ = _ := by rw [mul_left_comm, ← sq, sq_sqrt hp.le]
  have g : |ε*z*(ε*w)| ≤ L * D := by
    rw [abs_mul]
    calc
      _ ≤ √D * (L * √D) := mul_le_mul hz hw (abs_nonneg _) (sqrt_nonneg _)
      _ = _ := by rw [mul_left_comm, ← sq, sq_sqrt hp.le]
  have h : |2*(ε*v)*((S+ε*x)+S)*chord t| ≤ 8 * L * D := by
    have rs : |(S+ε*x)+S| ≤ 4 := by linarith [abs_add_le (S+ε*x) S]
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg pc, abs_of_pos two_pos]
    calc
      _ ≤ 2*L*4*D := by gcongr
      _ = _ := by ring
  have i : |2*(ε*u)*S*chord t| ≤ 4 * L * D := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg pc, abs_of_pos two_pos]
    calc
      _ ≤ 2*(L*√D)*2*√D := by gcongr
      _ = _ := by linear_combination 4*L * sq_sqrt hp.le
  have eq : halfSep ε S x z v u w t =
      ε*x*(ε*u) + ε*z*(ε*w) + 2*(ε*v)*((S+ε*x)+S)*chord t + 2*(ε*u)*S*chord t := by
    unfold halfSep; ring
  rw [eq]
  exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add f g)) h)) i).trans (le_of_eq (by unfold D; ring)))


private lemma radial_speed (he : 0 < ε) (hl : 0 ≤ L)
    (hd : ε^2 * (x^2 + z^2) ≤ sep ε S x z t)
    (hu : |u| ≤ L * √(x^2 + z^2)) :
    |ε*u| ≤ L * √(sep ε S x z t) := by
  have e : ε * √(x^2 + z^2) ≤ √(sep ε S x z t) := by
    apply le_sqrt_of_sq_le
    rw [mul_pow, sq_sqrt (by positivity)]
    exact hd
  rw [abs_mul, abs_of_pos he]
  exact (mul_le_mul_of_nonneg_left hu he.le).trans
    (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left e hl)

theorem variation_bound (he : 0 < ε) (he' : ε ≤ 1)
    (hs : 1/2 ≤ S) (hs' : S ≤ 2) (hr : 1/2 ≤ S + ε*x) (hr' : S + ε*x ≤ 2)
    (hab : a^2+b^2 ≤ 1) (hp : 0 < sep ε S x z t)
    (hv : |v| ≤ L) (hu : |u| ≤ L * √(x^2 + z^2)) (hw : |w| ≤ L * √(x^2 + z^2)) :
    ‖variation ε S a b x z v u w t‖ ≤ 46 * π * ε * L / sep ε S x z t := by
  have hl := (abs_nonneg v).trans hv
  have hc : 0 ≤ chord t := sq_nonneg _
  have h1 : chord t ≤ 1 := Real.sin_sq_le_one _
  have ec : 1 ≤ 4 * S * (S + ε*x) := by
    linarith only [mul_le_mul hs hr (by norm_num) (by linarith)]
  have hd : ε^2 * (x^2 + z^2) + chord t ≤ sep ε S x z t := by
    unfold sep
    exact add_le_add le_rfl (le_mul_of_one_le_left hc ec)
  have hcD : chord t ≤ sep ε S x z t := le_trans (le_add_of_nonneg_left (by positivity)) hd
  have hcR : chord t ≤ √(sep ε S x z t) :=
    le_sqrt_of_sq_le (by nlinarith only [hcD, mul_le_of_le_one_right hc h1])
  have hD := (le_add_of_nonneg_right hc).trans hd
  have xR : |ε*x| ≤ √(sep ε S x z t) := by
    apply le_sqrt_of_sq_le
    rw [sq_abs, mul_pow]
    exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg z)) (sq_nonneg _)) hD
  have zR : |ε*z| ≤ √(sep ε S x z t) := by
    apply le_sqrt_of_sq_le
    rw [sq_abs, mul_pow]
    exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg x)) (sq_nonneg _)) hD
  have vL : |ε*v| ≤ L := by
    rw [abs_mul, abs_of_pos he]
    exact (mul_le_of_le_one_left (abs_nonneg v) he').trans hv
  have uR := radial_speed he hl hD hu
  have wR := radial_speed he hl hD hw
  have hQ := halfSep_bound hp hl (by rwa [abs_of_pos (by linarith : 0 < S)])
    (by rwa [abs_of_pos (by linarith : 0 < S+ε*x)]) hcD hcR xR zR vL uR wR
  have ha : |a| ≤ 1 := by
    nlinarith [sq_abs a, sq_nonneg b]
  have hb : |b| ≤ 1 := by
    nlinarith [sq_abs b, sq_nonneg a]
  have q : |a*(ε*u+2*ε*v*chord t)+b*(ε*w)| ≤ 4 * L * √(sep ε S x z t) := by
    have r : |2*ε*v*chord t| ≤ 2*L*√(sep ε S x z t) := by
      rw [mul_assoc 2 ε v, abs_mul, abs_mul, abs_of_nonneg hc, abs_of_pos two_pos]
      gcongr
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul b]
    have := (abs_add_le (ε*u) (2*ε*v*chord t)).trans (add_le_add uR r)
    exact (add_le_add (mul_le_mul ha this (abs_nonneg _) zero_le_one)
      (mul_le_mul hb wR (abs_nonneg _) zero_le_one)).trans (le_of_eq (by ring))
  have pq := sqrt_pos.mpr hp
  unfold variation
  apply (norm_sub_le _ _).trans
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (mul_pos pi_pos he),
    abs_of_pos (mul_pos hp pq), norm_mul]
  have hq : ‖3*halfSep ε S x z v u w t / sep ε S x z t‖ ≤ 42*L := by
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3),
      abs_of_pos hp, div_le_iff₀ hp]
    linarith only [hQ]
  apply (add_le_add (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left q (mul_pos pi_pos he).le) (mul_pos hp pq).le)
    (mul_le_mul (pointwise he hab hp) hq (norm_nonneg _) (by positivity))).trans
  exact le_of_eq (by field_simp; ring)
end Bounds
end Dust.Finite
#print axioms Dust.Finite.component_deriv
#print axioms Dust.Finite.variation_bound

