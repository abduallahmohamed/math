import Character

namespace Multiple
variable {a b d y k p f F s : ℕ}

def Screen (B M t a b k : ℕ) : Prop :=
  let n := (a+b)^2+B^2-2*B*(a+b)
  let e := t*k*a*b-M
  M ≤ t*k*a*b → e ∣ n → e ≠ 0 ∧ ¬ Allowed (n/e)

instance (B M t a b k : ℕ) : Decidable (Screen B M t a b k) := by
  unfold Screen Allowed
  exact inferInstance

set_option maxHeartbeats 2500000 in
theorem table : ∀ a ∈ Finset.range 4, 0<a →
    ∀ b ∈ Finset.range 31, a≤b →
    ∀ k ∈ Finset.range 13, k%2=1 →
      Screen 3 4 1 a b k ∧ Screen 1 36 3 a b k := by decide +kernel

theorem reject {B M t : ℕ} (h : Curve B (M*y) (t*k*y) a b)
    (ok : Allowed y) (c : Screen B M t a b k) : False := by
  have pos := ok.1
  unfold Curve at h
  have lo : M ≤ t*k*a*b := by
    by_contra! bad
    nlinarith [Nat.mul_lt_mul_of_pos_right bad (show 0<y by omega),
      sq_nonneg ((a:ℤ)+b-B)]
  have eq : (a+b)^2+B^2-2*B*(a+b)=(t*k*a*b-M)*y := by
    rw [Nat.sub_mul]
    have z : (a+b)^2+B^2+M*y=t*k*a*b*y+2*B*(a+b) := by nlinarith
    omega
  unfold Screen at c
  dsimp only at c
  rw [eq] at c
  obtain ⟨ne,no⟩ := c lo (dvd_mul_right _ _)
  rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero ne)] at no
  exact no ok

theorem middle (h : Bottom 3 (4*y) (k*y) a b d) (ok : Allowed y)
    (odd : k%2=1) : False := by
  have yp := ok.1
  have ap := h.pos
  have kp : 1≤k := by omega
  have z := h.size
  have low : y ≤ k*y := Nat.le_mul_of_pos_left y kp
  have al : a≤2 := by
    by_contra! bad
    have sq : 9 ≤ a^2 := by nlinarith
    nlinarith [Nat.mul_le_mul_right (a^2) low,
      Nat.mul_le_mul (show 4≤y by omega) sq,Nat.mul_le_mul_left y sq,
      Nat.mul_le_mul_right (a^2-9) (show 4≤y by omega),
      Nat.mul_sub y (a^2) 9,Nat.mul_sub 4 (a^2) 9]
  have kl : k≤12 := by
    by_contra! bad
    nlinarith [Nat.mul_le_mul_right y bad, Nat.le_mul_of_pos_right (k*y) (by positivity : 0<a^2)]
  have bl : b≤30 := by
    by_contra! bad
    have ab : 31 ≤ a*b := le_trans (show 31≤b by omega) (Nat.le_mul_of_pos_left b ap)
    have q := Nat.mul_le_mul_left (a*b) low
    nlinarith [h.neighbor, Nat.mul_le_mul_right (a*b) (show 3≤y by omega),
      Nat.mul_le_mul_left y ab,show a^2≤4 by nlinarith]
  have scr := (table a (Finset.mem_range.mpr (by omega)) ap b
    (Finset.mem_range.mpr (by omega)) h.ab k (Finset.mem_range.mpr (by omega)) odd).1
  exact reject (by simpa using h.curve : Curve 3 (4*y) (1*k*y) a b) ok scr

theorem last (h : Bottom 1 (36*y) (3*k*y) a b d) (ok : Allowed y)
    (odd : k%2=1) : False := by
  have yp := ok.1
  have ap := h.pos
  have kp : 1≤k := by omega
  have z := h.size
  have low : 3*y ≤ 3*k*y := Nat.mul_le_mul_right _ (by omega)
  have al : a≤3 := by
    by_contra! bad
    have sq : 16 ≤ a^2 := by nlinarith
    have q := Nat.mul_le_mul_right (a^2) low
    nlinarith [Nat.mul_le_mul_left y sq, Nat.mul_le_mul_right (a^2) yp]
  have kl : k≤12 := by
    by_contra! bad
    have t : 1≤a^2 := by nlinarith
    nlinarith [Nat.mul_le_mul_right y bad,Nat.mul_le_mul_left (3*k*y) t,
      Nat.mul_le_mul_right (a^2) low, Nat.mul_le_mul_left y t, Nat.mul_le_mul_right (a^2) yp]
  have bl : b≤30 := by
    by_contra! bad
    have ab : 31 ≤ a*b := le_trans (show 31≤b by omega) (Nat.le_mul_of_pos_left b ap)
    have q := Nat.mul_le_mul_left (a*b) low
    nlinarith [h.neighbor, Nat.mul_le_mul_right (a*b) yp,
      Nat.mul_le_mul_left y ab,show a^2≤9 by nlinarith]
  have scr := (table a (Finset.mem_range.mpr (by omega)) ap b
    (Finset.mem_range.mpr (by omega)) h.ab k (Finset.mem_range.mpr (by omega)) odd).2
  exact reject h.curve ok scr

#print axioms table
#print axioms reject
#print axioms middle
#print axioms last
end Multiple
