import Ring.SpatialClassical

noncomputable section
open scoped ContDiff
namespace Dust.Spectral.Spatial
variable {χ f : Space → ℝ}

theorem lap_smooth (hc : ContDiff ℝ ∞ χ) : ContDiff ℝ ∞ (spaceLap χ) :=
  ContDiff.sum fun i _ => smooth_stationary_partial (smooth_stationary_partial hc i.succ) i.succ

theorem lap_compact (hs : HasCompactSupport χ) : HasCompactSupport (spaceLap χ) := by
  have hd (i : Fin 3) : HasCompactSupport (partialD i.succ (partialD i.succ χ)) :=
    (hs.fderiv_apply ℝ (spacePart (basis i.succ))).fderiv_apply ℝ (spacePart (basis i.succ))
  unfold spaceLap
  simp only [Fin.sum_univ_three]
  exact ((hd 0).add (hd 1)).add (hd 2)

private lemma cut_product {u v : Space → ℝ} (hu : Differentiable ℝ u)
    (hv : Differentiable ℝ v) (i : Index) :
    partialD i (u * v) = partialD i u * v + u * partialD i v := by
  funext x
  simp only [partialD,fderiv_mul (hu x) (hv x),add_apply,
    smul_apply,Pi.add_apply,Pi.mul_apply,smul_eq_mul]
  ring

private lemma cut_second (hc : ContDiff ℝ ∞ χ) (hf : ContDiff ℝ 2 f) (i : Index) (x : Space) :
    partialD i (partialD i (χ * f)) x =
    χ x * partialD i (partialD i f) x + partialD i (partialD i χ) x * f x +
      2 * (partialD i χ x * partialD i f x) := by
  have dc := hc.differentiable (by simp)
  have df := hf.differentiable (by norm_num)
  have ddc := (smooth_stationary_partial hc i).differentiable (by simp)
  have hdf : ContDiff ℝ 1 (partialD i f) :=
    (hf.fderiv_right (by norm_num)).clm_apply contDiff_const
  have ddf := hdf.differentiable one_ne_zero
  rw [cut_product dc df]
  have hsum (u v : Space → ℝ) (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) :
      partialD i (u + v) x = partialD i u x + partialD i v x := by
    rw [partialD,fderiv_add (hu x) (hv x)]
    rfl
  rw [hsum _ _ (ddc.mul df) (dc.mul ddf),cut_product ddc df,cut_product dc ddf]
  simp only [Pi.add_apply,Pi.mul_apply]
  ring

theorem cut_lap (hc : ContDiff ℝ ∞ χ) (hf : ContDiff ℝ 2 f) :
    spaceLap (χ * f) = χ * spaceLap f + (spaceLap χ) * f +
      (2:ℝ) • (∑ i : Fin 3, partialD i.succ χ * partialD i.succ f) := by
  funext x
  simp only [spaceLap,Pi.add_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,
    Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib,cut_second hc hf]

theorem cut_lap_div (hc : ContDiff ℝ ∞ χ) (hf : ContDiff ℝ 2 f) :
    spaceLap (χ * f) = χ * spaceLap f - (spaceLap χ) * f +
      (2:ℝ) • (∑ i : Fin 3, partialD i.succ (partialD i.succ χ * f)) := by
  funext x
  simp only [spaceLap,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,
    Finset.sum_apply,Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib,cut_second hc hf]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cut_product ((smooth_stationary_partial hc i.succ).differentiable (by simp))
    (hf.differentiable (by norm_num))]
  simp only [Pi.add_apply,Pi.mul_apply]
  ring

end Dust.Spectral.Spatial
