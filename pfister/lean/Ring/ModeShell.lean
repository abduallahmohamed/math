import Ring.FirstShell
import Ring.SecondShell
import Ring.ModeIntegral

noncomputable section
open Real MeasureTheory
namespace Dust.Clock
variable {r s : ℝ}

lemma second_low (n : ℕ) (hr : 0 < r) (hs : 0 < s) (hne : r ≠ s) :
    secondShell r s (1-(n:ℤ)) = if s < r then
      (↑(2*π:ℝ):ℂ) * n * (s:ℂ)^n / (s*r^(n+1)) else 0 := by
  rw [show 1-(n:ℤ) = -(n:ℤ)+1 by ring,second_by_parts _ hr hs hne]
  change _ * firstShell r s _ = _
  rw [first_low n hr hs hne]
  split_ifs
  · push_cast
    rw [div_pow,pow_succ]
    ring
  · simp

lemma second_high (n : ℕ) (hr : 0 < r) (hs : 0 < s) (hne : r ≠ s) :
    secondShell r s (1+(n:ℤ)) = if s < r then 0 else
      (↑(2*π:ℝ):ℂ) * n * (r:ℂ)^n / (r*s^(n+1)) := by
  rw [add_comm 1,second_by_parts _ hr hs hne]
  change _ * firstShell r s _ = _
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.cast_succ,first_high n hr hs hne]
    split_ifs
    · simp
    · have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
      have hs' : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
      push_cast
      simp only [div_pow,pow_succ]
      field_simp

lemma second_zero (hr : 0 < r) (hs : 0 < s) (hne : r ≠ s) :
    secondShell r s 0 = if s < r then (↑(2*π:ℝ):ℂ) / r^2 else 0 := by
  have he := second_low 1 hr hs hne
  have hs' : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  norm_num at he
  rw [he]
  split_ifs
  · field_simp
    push_cast; rfl
  · rfl

def modeShell (w f : ℝ → ℝ) (k : ℤ) (r s : ℝ) : ℂ :=
  (s:ℂ) * ∫ θ in (-π)..π, (w s:ℂ) *
    (((f s:ℂ)*circleMap 0 1 θ ^ k - f r) / ((r:ℂ) - s*circleMap 0 1 θ)^2)

lemma mode_split (w f : ℝ → ℝ) (k : ℤ) (hr : 0 < r) (hs : 0 < s) (hne : r ≠ s) :
    modeShell w f k r s = (s:ℂ) * ((w s:ℂ) * ((f s:ℂ)*secondShell r s k -
      (f r:ℂ)*secondShell r s 0)) := by
  unfold modeShell secondShell
  rw [intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul (f s:ℂ),
      ← intervalIntegral.integral_const_mul (f r:ℂ)]
  have hi (j : ℤ) (c : ℂ) : Continuous (fun θ =>
      c * (circleMap 0 1 θ ^ j / ((r:ℂ) - s*circleMap 0 1 θ)^2)) :=
    continuous_const.mul (second_cont j hr hs hne)
  rw [← intervalIntegral.integral_sub ((hi k (f s)).intervalIntegrable _ _)
      ((hi 0 (f r)).intervalIntegrable _ _)]
  simp only [zpow_zero,sub_div,mul_div_assoc,mul_one_div]

open Set
variable {w f : ℝ → ℝ}

lemma shell_transfer (k : ℤ) (F : ℝ → ℝ)
    (he : ∀ s : ℝ, 0 < s → r ≠ s → modeShell w f k r s = (F s:ℂ)) :
    (∫ s in Ioc (0:ℝ) 2, modeShell w f k r s) = Complex.ofReal (∫ s in (0:ℝ)..2, F s) := by
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 2),← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae
    (Measure.ae_ne volume r)] with s hs hn
  exact he s hs.1 hn.symm

theorem Profile.shell_low (h : Profile w) (hf : Continuous f) (n : ℕ)
    (hr : 0 < r) (hr2 : r ≤ 2) :
    (∫ s in Ioc (0:ℝ) 2, modeShell w f (1-(n:ℤ)) r s) =
      ((p w r*(innerMode w f n r - f r):ℝ):ℂ) := by
  rw [← h.low_integral hf n hr hr2]
  apply shell_transfer
  intro s hs hn
  rw [mode_split _ _ _ hr hs hn,second_zero hr hs hn,second_low n hr hs hn]
  split_ifs
  · unfold q
    push_cast
    ring
  · simp

theorem Profile.shell_high (h : Profile w) (hf : Continuous f) (n : ℕ)
    (hr : 0 < r) (hr2 : r ≤ 2) :
    (∫ s in Ioc (0:ℝ) 2, modeShell w f (1+(n:ℤ)) r s) =
      ((p w r*(outerMode w f n r - f r):ℝ):ℂ) := by
  rw [← h.high_integral hf n hr hr2]
  apply shell_transfer
  intro s hs hn
  rw [mode_split _ _ _ hr hs hn,second_zero hr hs hn,second_high n hr hs hn]
  have hs' : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  split_ifs
  · unfold q
    push_cast
    ring
  · unfold q
    push_cast
    rw [pow_succ]
    field_simp
    ring

end Dust.Clock
