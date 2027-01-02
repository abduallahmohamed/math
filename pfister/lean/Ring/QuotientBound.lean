import Ring.DiskVariation
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
open MeasureTheory Real Set
namespace Dust.Finite
open Dust.Force

def shift (X V : Plane → Plane) (t : ℝ) (p : Plane) := X p + t • V p

def shiftW (w g : Plane → ℝ) (t : ℝ) (p : Plane) := w p + t • g p

variable {ε a b m L W t : ℝ} {X V : Plane → Plane} {w g : Plane → ℝ} {p q : Plane}

theorem shift_deriv (X V : Plane → Plane) (r : ℝ) (j : Plane) (i : Fin 2) :
    HasDerivAt (fun τ => shift X V τ j i) (V j i) r := by
  simpa only [shift, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, one_mul] using
    ((hasDerivAt_id' r).mul_const (V j i)).const_add (X j i)

@[simp] theorem shift_zero (X V : Plane → Plane) : shift X V 0 = X := by
  funext p
  simp [shift]

theorem quotient_eq (he : 0 < ε) (hm : 0 < m) (ht : 0 < t) (hn : q ≠ p)
    (hp : ∀ r ∈ Icc 0 t, 1/2 ≤ 1+ε*shift X V r p 0 ∧ 1+ε*shift X V r p 0 ≤ 2)
    (hq : ∀ r ∈ Icc 0 t, 1/2 ≤ 1+ε*shift X V r q 0 ∧ 1+ε*shift X V r q 0 ≤ 2)
    (hs : ∀ r ∈ Icc 0 t, m*‖p-q‖ ≤ ‖shift X V r p-shift X V r q‖) :
    ∃ r ∈ Ioo 0 t, (kernel ε a b (shift X V t) (shiftW w g t) p q - kernel ε a b X w p q)/t =
      dkernel ε a b (shift X V r) V w p q + kernel ε a b (shift X V t) g p q := by
  have d (r : ℝ) (hr : r ∈ Icc 0 t) :
      HasDerivAt (fun y => kernel ε a b (shift X V y) w p q)
        (dkernel ε a b (shift X V r) V w p q) r :=
    pair_deriv he (lt_of_lt_of_le (by norm_num) (hq r hr).1)
      (lt_of_lt_of_le (by norm_num) (hp r hr).1)
      ((mul_pos hm (norm_pos_iff.mpr (sub_ne_zero.mpr hn.symm))).trans_le (hs r hr))
      (shift_deriv X V)
  obtain ⟨r,hr,hd⟩ := exists_hasDerivAt_eq_slope _ _ ht
    (fun y hy => (d y hy).continuousAt.continuousWithinAt) (fun y hy => d y (Ioo_subset_Icc_self hy))
  rw [shift_zero, sub_zero] at hd
  refine ⟨r, hr, ?_⟩
  rw [hd]
  unfold kernel shiftW
  rw [smul_eq_mul]
  field_simp
  ring

theorem kernel_bound (he : 0 < ε) (hab : a^2+b^2 ≤ 1) (hm : 0 < m) (hW : 0 ≤ W)
    (hn : q ≠ p) (hw : ‖w q‖ ≤ W)
    (hp : 1/2 ≤ 1+ε*X p 0) (hq : 1/2 ≤ 1+ε*X q 0)
    (hs : m*‖p-q‖ ≤ ‖X p-X q‖) :
    ‖kernel ε a b X w p q‖ ≤ W*(2*π)/m * envelope (p-q) := by
  have hpq := norm_pos_iff.mpr (sub_ne_zero.mpr hn.symm)
  have hd := (mul_pos hm hpq).trans_le hs
  have hr : 1/2 ≤ 1+ε*X q 0+ε*(X p-X q) 0 := by
    rw [PiLp.sub_apply]
    linarith only [hp]
  have hh := force_bound (z := (X p-X q) 1) he hq hr hab ((coords _) ▸ sq_pos_of_pos hd)
  rw [← coords, Real.sqrt_sq hd.le] at hh
  rw [kernel, norm_mul]
  calc
    _ ≤ W * (2*π / ‖X p - X q‖) := mul_le_mul hw hh (norm_nonneg _) hW
    _ ≤ W * (2*π / (m * ‖p-q‖)) := by gcongr
    _ = (W * (2*π) / m) * ‖p-q‖⁻¹ := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)

theorem quotient_bound (he : 0 < ε) (he' : ε ≤ 1) (hab : a^2+b^2 ≤ 1)
    (hm : 0 < m) (hl : 0 < L) (hW : 0 ≤ W) (ht : 0 < t) (hn : q ≠ p)
    (hw : ‖w q‖ ≤ W) (hg : ‖g q‖ ≤ W) (hv : |V q 0| ≤ L)
    (hp : ∀ r ∈ Icc 0 t, 1/2 ≤ 1+ε*shift X V r p 0 ∧ 1+ε*shift X V r p 0 ≤ 2)
    (hq : ∀ r ∈ Icc 0 t, 1/2 ≤ 1+ε*shift X V r q 0 ∧ 1+ε*shift X V r q 0 ≤ 2)
    (hs : ∀ r ∈ Icc 0 t, m*‖p-q‖ ≤ ‖shift X V r p-shift X V r q‖)
    (hvel : ∀ r ∈ Icc 0 t, ‖V p-V q‖ ≤ L*‖shift X V r p-shift X V r q‖) :
    ‖(kernel ε a b (shift X V t) (shiftW w g t) p q - kernel ε a b X w p q)/t‖ ≤
      (W*(92*π*L)/m + W*(2*π)/m)*envelope (p-q) := by
  obtain ⟨r,hr,e⟩ := quotient_eq (a := a) (b := b) (w := w) (g := g) he hm ht hn hp hq hs
  have hr' := Ioo_subset_Icc_self hr
  have h : t ∈ Icc 0 t := right_mem_Icc.mpr ht.le
  rw [e, add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    (dkernel_bound he he' hab hm hl hW hn hw (hp r hr') (hq r hr') (hs r hr') hv (hvel r hr'))
    (kernel_bound he hab hm hW hn hg (hp t h).1 (hq t h).1 (hs t h)))

end Dust.Finite
#print axioms Dust.Finite.quotient_bound
