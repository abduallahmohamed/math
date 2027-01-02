import Mathlib.Tactic.LinearCombination
import Ring.GravityMode
import Ring.TranslationMode

noncomputable section
open MeasureTheory Set Dust.Finite
open scoped NNReal
namespace Dust.Clock
variable {w f g : ℝ → ℝ} {n : ℕ}

lemma paired_elimination
    (hl : ∀ r ∈ Ioc (0:ℝ) 2, innerMode w f n r - f r = (1+(n:ℝ))^2*g r)
    (hh : ∀ r ∈ Ioc (0:ℝ) 2, outerMode w g n r - g r = (1-(n:ℝ))^2*f r)
    (r : ℝ) (hr : r ∈ Ioc (0:ℝ) 2) :
    outerMode w (fun s => innerMode w f n s - f s) n r - innerMode w f n r =
      (n:ℝ)^2*((n:ℝ)^2-2)*f r := by
  have he : outerMode w (fun s => innerMode w f n s - f s) n r =
      (1+(n:ℝ))^2 * outerMode w g n r := by
    unfold outerMode
    rw [mul_left_comm,← intervalIntegral.integral_const_mul ((1+(n:ℝ))^2)]
    congr 1
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hr.2]
    intro s hs
    dsimp only
    rw [hl s ⟨hr.1.trans_le hs.1,hs.2⟩]
    ring
  rw [he]
  linear_combination (1+(n:ℝ))^2 * hh r hr - hl r hr

lemma Profile.paired_kernel (h : Profile w) (hf : Continuous f) (hg : Continuous g) (hn : 1 ≤ n)
    (hl : ∀ r ∈ Ioc (0:ℝ) 2, innerMode w f n r - f r = (1+(n:ℝ))^2*g r)
    (hh : ∀ r ∈ Ioc (0:ℝ) 2, outerMode w g n r - g r = (1-(n:ℝ))^2*f r) :
    ∀ r ∈ Icc (0:ℝ) 2, f r = (if n = 1 then f 2 else 0) ∧ g r = 0 := by
  let c := if n = 1 then f 2 else 0
  have he := paired_elimination hl hh
  have hc : ∀ r ∈ Icc (0:ℝ) 2, f r = c := by
    by_cases hn' : n = 1
    · subst n
      simp only [c,ite_true]
      apply h.translation_kernel hf
      intro r hr
      rw [he r hr]
      norm_num
    · simp only [c,ite_eq_right hn']
      exact h.pair_kernel hf (by omega) he
  have hz : Ioc (0:ℝ) 2 ⊆ {r | g r = 0} := by
    intro r hr
    have hi : innerMode w f n r = c := by
      have ht : innerMode w f n r = innerMode w (fun _ => c) n r := by
        unfold innerMode moment
        have ht' : (∫ s in (0:ℝ)..r, q w s*s^n*f s) = ∫ s in (0:ℝ)..r, q w s*s^n*c := by
          apply intervalIntegral.integral_congr
          rw [uIcc_of_le hr.1.le]
          intro s hs
          dsimp only
          rw [hc s ⟨hs.1,hs.2.trans hr.2⟩]
        rw [ht']
      rw [ht]
      by_cases hn' : n = 1
      · subst n
        simp only [innerMode,moment,intervalIntegral.integral_mul_const]
        have hi := h.inner_translation hr.1
        simp only [innerMode,moment,mul_one] at hi
        linear_combination c * hi
      · simp [c,hn',innerMode,moment]
    have ht := hl r hr
    rw [hi,hc r ⟨hr.1.le,hr.2⟩,sub_self] at ht
    exact (mul_eq_zero.mp ht.symm).resolve_left (by positivity)
  have hd := closure_minimal hz (isClosed_eq hg continuous_const)
  rw [closure_Ioc (by norm_num : (0:ℝ) ≠ 2)] at hd
  exact fun r hr => ⟨hc r hr,hd hr⟩

theorem Profile.gravity_pair_kernel (h : Profile w) (hf : Continuous f) (hg : Continuous g)
    (hn : 1 ≤ n) {X Y : XY → ℂ} {K L : ℝ≥0}
    (hx : IsMode X f (1-(n:ℤ))) (hy : IsMode Y g (1+(n:ℤ)))
    (hx' : LipschitzWith K X) (hy' : LipschitzWith L Y)
    (hl : ∀ r ∈ Ioc (0:ℝ) 2, (∫ y, modeKernel w X r y) =
      ((p w r*((1+(n:ℝ))^2*g r):ℝ):ℂ))
    (hh : ∀ r ∈ Ioc (0:ℝ) 2, (∫ y, modeKernel w Y r y) =
      ((p w r*((1-(n:ℝ))^2*f r):ℝ):ℂ)) :
    ∀ r ∈ Icc (0:ℝ) 2, f r = (if n = 1 then f 2 else 0) ∧ g r = 0 := by
  apply h.paired_kernel hf hg hn
  · intro r hr
    exact mul_left_cancel₀ (h.p_pos hr.1).ne' (Complex.ofReal_injective
      ((h.gravity_low hf n hx hx' hr).symm.trans (hl r hr)))
  · intro r hr
    exact mul_left_cancel₀ (h.p_pos hr.1).ne' (Complex.ofReal_injective
      ((h.gravity_high hg n hy hy' hr).symm.trans (hh r hr)))

end Dust.Clock
