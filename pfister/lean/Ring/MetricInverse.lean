import Ring.ChartStar

noncomputable section
open scoped ContDiff
namespace Dust.Spectral

theorem metric_inverse_smooth {g : Metric}
    (hg : ∀ i j, ContDiff ℝ ∞ (fun x => g x i j)) (hn : ∀ x, (g x).det < 0) :
    ∀ i j, ContDiff ℝ ∞ (fun x => (g x)⁻¹ i j) := by
  intro i j
  rw [contDiff_iff_contDiffAt]
  intro x
  have hd := RelMotion.tensor_det_smooth (G:=g) (x:=x)
    (fun k l => (hg k l).contDiffAt)
  have ha : ContDiffAt ℝ ∞ (fun y => (g y).adjugate i j) x := by
    simp only [Matrix.adjugate_apply]
    apply RelMotion.tensor_det_smooth (G:=fun y => (g y).updateRow j (Pi.single i 1))
    intro k l
    by_cases h : k = j
    · subst k
      simp only [Matrix.updateRow_self]
      exact contDiffAt_const
    simp only [Matrix.updateRow_ne h]
    exact (hg k l).contDiffAt
  simp only [Matrix.inv_def,Matrix.smul_apply,Ring.inverse_eq_inv,smul_eq_mul]
  exact (hd.inv (hn x).ne).mul ha

theorem metric_inverse {g : Metric} (hn : ∀ x, (g x).det < 0) (x : Space) :
    g x * (g x)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hn x).ne)

end Dust.Spectral
