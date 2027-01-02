import Ring.AngleData

open Real Set
noncomputable section
namespace Dust.Finite

private theorem chord_floor {e t : ℝ} (he : 0 ≤ e) (ht : 0 ≤ t) (hc : e*t ≤ 1) :
    t^2 ≤ scaledChord e t := by
  rcases he.eq_or_lt with h|h
  · subst e
    simp only [scaledChord,zero_mul,mul_zero,sinc_zero,mul_one]
    exact pow_le_pow_left₀ ht (by nlinarith [two_le_pi]) 2
  · have hm := mul_nonneg he ht
    have hl : (e*t)^2 ≤ chord (e*t) :=
      pow_le_pow_left₀ hm (le_sin_mul hm hc) 2
    rw [mul_pow,chord_rescale] at hl
    exact le_of_mul_le_mul_left hl (sq_pos_of_pos h)

private theorem chord_ceiling {e t : ℝ} (ht : 0 ≤ t) :
    scaledChord e t ≤ (2*t)^2 := by
  unfold scaledChord
  rw [← sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ π/2*t)]
  apply (mul_le_of_le_one_right (by positivity) (abs_sinc_le_one _)).trans
  exact mul_le_mul_of_nonneg_right (by linarith [pi_le_four]) ht

theorem angle_mem {e t : ℝ} (he : 0 ≤ e) (hu : e ≤ 1/24) (ht : 0 ≤ t) (hc : e*t ≤ 1) :
    angleData e t ∈ angleBox := by
  have hx : 0 < 1+t^2 := by positivity
  have hs : 0 < shrink t := by unfold shrink; positivity
  have hi : (1+t^2)*shrink t^2 = 1 := by
    rw [shrink,inv_pow,Real.sq_sqrt hx.le,mul_inv_cancel₀ hx.ne']
  have ht' : 0 ≤ t^2 * shrink t^2 := by positivity
  have hs' : shrink t ≤ 1 := by nlinarith
  have low := chord_floor he ht hc
  have hz := (sq_nonneg t).trans low
  have upper : scaledChord e t * shrink t^2 ≤ 4 := by
    nlinarith [mul_le_mul_of_nonneg_right (chord_ceiling (e := e) ht) (sq_nonneg (shrink t)),
      sq_nonneg (shrink t)]
  have hm : e^2*scaledChord e t ≤ 1 := by
    rw [← chord_rescale,chord,← sq_abs]
    simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) (abs_sin_le_one (π/2*(e*t))) 2
  have hp : (e*scaledChord e t*shrink t)^2 ≤ 1*4 := by
    rw [show (e*scaledChord e t*shrink t)^2 =
      e^2*scaledChord e t*(scaledChord e t*shrink t^2) by ring]
    exact mul_le_mul hm upper (by positivity) zero_le_one
  refine ⟨⟨he,hu⟩,⟨hs.le,hs'⟩,⟨mul_nonneg hz (sq_nonneg _),upper⟩,
    ⟨mul_nonneg (mul_nonneg he hz) hs.le,?_⟩,?_⟩
  · change e*scaledChord e t*shrink t ≤ 2
    nlinarith
  · change 1 ≤ shrink t^2 + scaledChord e t * shrink t^2
    nlinarith [mul_le_mul_of_nonneg_right low (sq_nonneg (shrink t))]

end Dust.Finite
#print axioms Dust.Finite.angle_mem
