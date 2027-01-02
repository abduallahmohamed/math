import Ring.NewtonMajorant
noncomputable section
open MeasureTheory Filter Topology Set
namespace Dust.Spectral
set_option maxHeartbeats 800000
variable {n : ℕ} {K b : Space → ℝ} {C : ℝ}

lemma scaled_weight_anti (hn : n ≤ 2) {y z : Space} (h : radial z ≤ radial y) :
    (1 + radial y)^n * massWeight y ≤ (1 + radial z)^n * massWeight z := by
  have he (x : Space) : (1 + radial x)^n * massWeight x = ((1 + radial x)^(4-n))⁻¹ := by
    have := radius_nn x
    unfold massWeight
    rw [inv_pow, show (4:ℕ) = n + (4-n) by omega, pow_add]
    field_simp
    congr 1; omega
  rw [he,he]
  have := radius_nn z
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) _)

def nearPart (K b : Space → ℝ) (x z : Space) :=
  if radial z < radial (x-z) then K z * b (x-z) else 0

def farPart (K b : Space → ℝ) (x y : Space) :=
  if radial (x-y) < radial y then 0 else K (x-y) * b y

lemma nearPart_bound (hn : n ≤ 2) (hc : 0 ≤ C)
    (hk : ∀ z, |K z| ≤ (radial z)⁻¹ ^ n) (hb : ∀ y, |b y| ≤ C * massWeight y)
    (x z : Space) : (1 + radial x)^n * |nearPart K b x z| ≤
      (2^n * C) * nearWeight n z := by
  have hx := radius_nn x
  have hz := radius_nn z
  have hy := radius_nn (x-z)
  have hm := massWeight_nn z
  unfold nearPart
  split_ifs with h
  · have ht := radial_add_le (x-z) z
    rw [sub_add_cancel] at ht
    rw [abs_mul]
    calc
      _ ≤ (2 * (1 + radial (x-z)))^n * ((radial z)⁻¹^n * (C * massWeight (x-z))) := by
        gcongr
        · linarith
        · exact hk z
        · exact hb _
      _ = (2^n * C) * ((1 + radial (x-z))^n * massWeight (x-z) * (radial z)⁻¹^n) := by
        rw [mul_pow]; ring
      _ ≤ _ := by
        unfold nearWeight
        gcongr _ * (?_ * _)
        exact scaled_weight_anti hn h.le
  · rw [abs_zero,mul_zero]
    unfold nearWeight
    positivity

lemma farPart_bound (n : ℕ) (hk : ∀ z, |K z| ≤ (radial z)⁻¹ ^ n)
    (x y : Space) : radial x ^ n * |farPart K b x y| ≤ 2^n * |b y| := by
  have hx := radius_nn x
  have hz := radius_nn (x-y)
  unfold farPart
  split_ifs with h
  · rw [abs_zero,mul_zero]; positivity
  have ht := radial_add_le (x-y) y
  rw [sub_add_cancel] at ht
  rw [abs_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply (mul_le_mul_of_nonneg_left (hk _) (pow_nonneg hx n)).trans
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rcases hz.eq_or_lt with he|hp
  · rw [← he,inv_zero,mul_zero]; norm_num
  rw [← div_eq_mul_inv,div_le_iff₀ hp]
  linarith

end Dust.Spectral
