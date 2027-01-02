import Ring.NewtonAsymptotic
noncomputable section
open MeasureTheory Filter Topology Set
namespace Dust.Spectral
set_option maxHeartbeats 800000
variable {n : ℕ} {K b : Space → ℝ} {C : ℝ}

lemma massWeight_le_one (y : Space) : massWeight y ≤ 1 := by
  have := radius_nn y
  exact pow_le_one₀ (by positivity : 0 ≤ (1 + radial y)⁻¹)
    (inv_le_one_of_one_le₀ (by linarith))

lemma local_weight_bound (n : ℕ) {x y : Space} (h : radial (x-y) ≤ 1)
    (hc : 0 ≤ C) (hk : ∀ z, |K z| ≤ (radial z)⁻¹ ^ n)
    (hb : ∀ z, |b z| ≤ C * massWeight z) :
    (1 + radial x)^n * |K (x-y) * b y| ≤ 16 * (2^n * C) * nearWeight n (x-y)
      ∨ radial (x-y) < radial y := by
  by_cases he : radial (x-y) < radial y
  · exact Or.inr he
  left
  have hx := radius_nn x
  have hz := radius_nn (x-y)
  have ht := radial_add_le (x-y) y
  rw [sub_add_cancel] at ht
  have hw : 1 ≤ 16 * massWeight (x-y) := by
    have hh := pow_le_pow_left₀ (by positivity) (by linarith : 1 + radial (x-y) ≤ 2) 4
    unfold massWeight
    rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    linarith
  rw [abs_mul]
  calc
    _ ≤ (2 * (1 + radial (x-y)))^n * ((radial (x-y))⁻¹^n * (C * (16 * massWeight (x-y)))) := by
      gcongr
      · linarith
      · exact hk _
      · exact (hb y).trans (mul_le_mul_of_nonneg_left ((massWeight_le_one y).trans hw) hc)
    _ = _ := by unfold nearWeight; rw [mul_pow]; ring


theorem weighted_kernel_bound (hn : n ≤ 2) (hc : 0 ≤ C)
    (hk : ∀ z, |K z| ≤ (radial z)⁻¹ ^ n) (hb : ∀ y, |b y| ≤ C * massWeight y)
    (x y : Space) :
    (1 + radial x)^n * |K (x-y) * b y| ≤
      16 * (2^n * C) * nearWeight n (x-y) + (3^n * C) * massWeight y := by
  have hx := radius_nn x
  have hz := radius_nn (x-y)
  have hm := massWeight_nn y
  have hw : 0 ≤ nearWeight n (x-y) := by
    have := massWeight_nn (x-y)
    unfold nearWeight
    positivity
  by_cases h : radial (x-y) < radial y
  · have ht := nearPart_bound hn hc hk hb x (x-y)
    simp only [nearPart,sub_sub_cancel,ite_eq_left h] at ht
    apply ht.trans
    apply le_add_of_le_of_nonneg _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ hw
    nlinarith [show 0 ≤ 2^n * C by positivity]
  rcases le_total (radial (x-y)) 1 with hl|hl
  · exact le_add_of_le_of_nonneg ((local_weight_bound n hl hc hk hb).resolve_right h)
      (by positivity)
  apply le_add_of_nonneg_of_le (by positivity)
  have ht := radial_add_le (x-y) y
  rw [sub_add_cancel] at ht
  rw [abs_mul,← mul_assoc,mul_assoc (3^n)]
  apply mul_le_mul _ (hb _) (abs_nonneg _) (by positivity)
  apply (mul_le_mul_of_nonneg_left (hk _) (by positivity : 0 ≤ (1 + radial x)^n)).trans
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [← div_eq_mul_inv,div_le_iff₀ (by linarith : 0 < radial (x-y))]
  linarith

def kernelConstant (n : ℕ) :=
  16 * 2^n * (∫ z, nearWeight n z) + 3^n * (∫ y, massWeight y)

theorem weighted_potential (hn : n ≤ 2) (hc : 0 ≤ C)
    (mk : Measurable K) (mb : Measurable b)
    (hk : ∀ z, |K z| ≤ (radial z)⁻¹ ^ n) (hb : ∀ y, |b y| ≤ C * massWeight y)
    (x : Space) :
    (1 + radial x)^n * |∫ y, K (x-y) * b y| ≤ C * kernelConstant n := by
  have hi := newton_finite hn hc mk mb hk hb x
  have h₁ : Integrable (fun y => 16 * (2^n * C) * nearWeight n (x-y)) :=
    ((Measure.measurePreserving_sub_left volume x).integrable_comp_of_integrable
      (nearWeight_integrable hn)).const_mul _
  have h₂ : Integrable (fun y => (3^n * C) * massWeight y) := radial_decay.const_mul _
  have hx := radius_nn x
  rw [← Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity :
    0 ≤ (1 + radial x)^n)).trans
  rw [← integral_const_mul]
  apply (integral_mono (hi.norm.const_mul _) (h₁.add h₂) (fun y => by
    rw [Real.norm_eq_abs]
    exact weighted_kernel_bound hn hc hk hb x y)).trans
  simp only [Pi.add_apply]
  rw [integral_add h₁ h₂,integral_const_mul,integral_const_mul,integral_sub_left_eq_self]
  unfold kernelConstant
  exact le_of_eq (by ring)

end Dust.Spectral
