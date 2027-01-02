import Ring.WeakCoeff
import Ring.Perturb

noncomputable section
open MeasureTheory
namespace Dust.Spectral

abbrev ScalarOp := Coeff →L[ℝ] Coeff
abbrev first := ContinuousLinearMap.fst ℝ Coeff Coeff
abbrev second := ContinuousLinearMap.snd ℝ Coeff Coeff

def rotate : Op := second.prod (-first)
lemma rotate_norm (x : Pair) : ‖rotate x‖ = ‖x‖ := by
  change ‖(x.2,-x.1)‖ = _
  rw [Prod.norm_def,Prod.norm_def,norm_neg,max_comm]

def matrixOp (a b c d : ScalarOp) : Op :=
  (a.comp first + b.comp second).prod (c.comp first + d.comp second)

lemma matrix_bound {a b c d : ScalarOp} {k : ℝ} (hk : 0 ≤ k)
    (ha : ‖a‖ ≤ k) (hb : ‖b‖ ≤ k) (hc : ‖c‖ ≤ k) (hd : ‖d‖ ≤ k) :
    ‖matrixOp a b c d‖ ≤ 2*k := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  have aux (A B : ScalarOp) (hA : ‖A‖ ≤ k) (hB : ‖B‖ ≤ k) :
      ‖A x.1 + B x.2‖ ≤ 2*k*‖x‖ := by
    apply (norm_add_le _ _).trans
    rw [two_mul,add_mul]
    exact add_le_add ((A.le_opNorm _).trans
      (mul_le_mul hA (norm_fst_le x) (norm_nonneg _) hk))
      ((B.le_opNorm _).trans (mul_le_mul hB (norm_snd_le x) (norm_nonneg _) hk))
  rw [Prod.norm_def,max_le_iff]
  exact ⟨aux a b ha hb,aux c d hc hd⟩

/-- Two divergence rows in H⁻¹. The curl row rotates the input first. -/
def fluxOp (M : Op) : Op :=
  let row := first.comp ((lAction 0).op.comp M)
  row.prod (row.comp rotate)

theorem flux_bound (M : Op) : ‖fluxOp M‖ ≤ ‖(lAction 0).op‖ * ‖M‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  have aux (v : Pair) : ‖((lAction 0).op (M v)).1‖ ≤ ‖(lAction 0).op‖ * ‖M‖ * ‖v‖ :=
    (norm_fst_le _).trans ((((lAction 0).op.comp M).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right ((lAction 0).op.opNorm_comp_le M) (norm_nonneg v)))
  rw [Prod.norm_def,max_le_iff]
  exact ⟨aux x, (aux (rotate x)).trans (by rw [rotate_norm])⟩

def low : Op := inclusion (show (-1:ℝ) ≤ 0 by norm_num)
def weakOp (M D : Op) : Op := fluxOp M - low.comp D

theorem weak_bound (M D : Op) :
    ‖weakOp M D‖ ≤ ‖(lAction 0).op‖ * ‖M‖ + ‖low‖ * ‖D‖ :=
  (norm_sub_le _ _).trans (add_le_add (flux_bound M) (low.opNorm_comp_le D))

end Dust.Spectral
