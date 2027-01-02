import Ring.ChartStar
import Mathlib.LinearAlgebra.Matrix.Gershgorin

noncomputable section
namespace Dust.Spectral

/-- Strict diagonal dominance along the segment from the flat metric
prevents the determinant from crossing zero. No symmetry is needed. -/
theorem close_det_neg {g : Tensor} (hg : ∀ i j, |g i j - Dust.flat i j| ≤ 1/8) :
    g.det < 0 := by
  let L : ℝ → Tensor := fun t => RelMotion.flat + t • (g - RelMotion.flat)
  have hc : Continuous (fun t => (L t).det) :=
    Continuous.matrix_det (A:=L) (by unfold L; fun_prop)
  by_contra! h
  have h0 : (L 0).det ≤ 0 := by simp [L,RelMotion.flat_det]
  have h1 : 0 ≤ (L 1).det := by simpa [L] using h
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
    (show (0:ℝ) ∈ Set.Icc ((L 0).det) ((L 1).det) from ⟨h0,h1⟩)
  have hb (i j : Index) : |L t i j - Dust.flat i j| ≤ 1/8 := by
    simp only [L,Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,RelMotion.flat_eq,
      smul_eq_mul,add_sub_cancel_left,abs_mul,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (hg i j)
  apply (det_ne_zero_of_sum_row_lt_diag (A:=L t) ?_) he
  intro k
  have hd : 7/8 ≤ |L t k k| := by
    have hh := abs_le.mp (hb k k)
    by_cases hk : k = 0
    · simp [Dust.flat,hk] at hh
      subst k
      linarith [neg_le_abs (L t 0 0)]
    · simp [Dust.flat,hk] at hh
      linarith [le_abs_self (L t k k)]
  simp only [Real.norm_eq_abs]
  refine lt_of_le_of_lt (Finset.sum_le_sum (g:=fun _ => (1:ℝ)/8) ?_) ?_
  · intro j hj
    have hkj : k ≠ j := (Finset.mem_erase.mp hj).1.symm
    simpa [Dust.flat,hkj] using hb k j
  · simp [Finset.sum_const,Index]
    linarith
end Dust.Spectral
