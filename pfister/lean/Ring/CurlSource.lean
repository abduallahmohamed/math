import Ring.PointSource
import Ring.PairDiv
import Ring.RegularForce
import Ring.Residue

/-! The rotated force has no divergence away from the source and no
point mass at the source. Its leading radial flux cancels at each angle. -/
noncomputable section
open MeasureTheory Set Real Filter Topology
namespace Dust.Finite

theorem Regular.neg {L : ℝ} {F Fx Fz : Scalar} (hf : Regular L F Fx Fz) :
    Regular L (fun x z => -F x z) (fun x z => -Fx x z) (fun x z => -Fz x z) := by
  refine ⟨hf.cont.neg, hf.dx.neg, hf.dz.neg, ?_⟩
  intro X Z U W hx hz cu cw r hp
  convert (hf.path X Z U W hx hz cu cw r hp).neg using 1
  ring

theorem curl_source {ε S L : ℝ} (he : 0<ε) (hs : 1/2 ≤ S)
    (hr : ∀ x z, (x,z) ∈ puncture L → 1/2 ≤ S+ε*x ∧ S+ε*x ≤ 2) :
    Source L (2*π) 0 (force ε S 0 1) (fun x z => -force ε S 1 0 x z) := by
  have hs' : 0 < S := lt_of_lt_of_le (by norm_num) hs
  have hr' (x z : ℝ) (h : (x,z) ∈ puncture L) : 0 < S+ε*x :=
    lt_of_lt_of_le (by norm_num) (hr x z h).1
  constructor
  · refine ⟨_,_,_,_,force_regular he hs' hr', (force_regular he hs' hr').neg, ?_⟩
    intro x z h
    rw [pair_curl he hs' (hr' x z h) h.1, add_neg_cancel]
  · intro r h t
    have hp := polar_mem h.1 h.2 t
    have hd : (r*cos t)^2 + (r*sin t)^2 = r^2 := by
      rw [mul_pow,mul_pow,← mul_add,cos_sq_add_sin_sq,mul_one]
    have bound (a b : ℝ) (hab : a^2+b^2 ≤ 1) :
        ‖r * force ε S a b (r*cos t) (r*sin t)‖ ≤ 2*π := by
      have hb := force_bound he hs (hr _ _ hp).1 hab hp.1
      rw [hd, Real.sqrt_sq h.1.le] at hb
      rw [norm_mul, Real.norm_of_nonneg h.1.le, mul_comm]
      exact (le_div_iff₀ h.1).mp hb
    unfold polarVal
    rw [mul_neg, norm_neg]
    exact ⟨bound 0 1 (by norm_num), bound 1 0 (by norm_num)⟩
  · intro t
    have hd : 0 < cos t ^ 2 + sin t ^ 2 := by rw [cos_sq_add_sin_sq]; norm_num
    have h (a b : ℝ) (hab : a^2+b^2 ≤ 1) := residue he hs' hab hd
    have ht := ((h 0 1 (by norm_num)).const_mul (cos t)).sub
      ((h 1 0 (by norm_num)).const_mul (sin t))
    simp only [cos_sq_add_sin_sq, zero_mul, one_mul, zero_add, add_zero, div_one] at ht
    rw [show cos t * (sin t / S) - sin t * (cos t / S) = 0 by ring] at ht
    apply ht.congr'
    apply Eventually.of_forall
    intro r
    unfold flux polarVal
    ring

end Dust.Finite
#print axioms Dust.Finite.curl_source
