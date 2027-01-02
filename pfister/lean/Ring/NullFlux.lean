import Ring.GaugeFlux

noncomputable section
open scoped ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 1000000

private lemma stationary_zero (f : Space → ℝ) (x : Space) : partialD 0 f x = 0 := by
  have h : spacePart (basis 0) = 0 := by
    ext i
    simp [spacePart,basis]
  simp [partialD,h]

private lemma direction_swap {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (i j : Index) (x : Space) :
    partialD i (partialD j f) x = partialD j (partialD i f) x := by
  exact metricDD_swap (g:=fun y _ _ => f y) (fun _ _ => hf) i j 0 0 x

variable {C : Index → Space → ℝ}

lemma smooth_nullFlux (hc : ∀ b, ContDiff ℝ ∞ (C b)) (i : Fin 3) (b : Index) :
    ContDiff ℝ ∞ (nullFlux C i b) := by
  unfold nullFlux
  apply (smooth_stationary_partial (hc i.succ) b).sub
  split_ifs
  · exact ContDiff.sum fun j _ => smooth_stationary_partial (hc j.succ) j.succ
  exact contDiff_const

private lemma partial_sub {f g : Space → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (i : Index) (x : Space) :
    partialD i (fun y => f y - g y) x = partialD i f x - partialD i g x := by
  unfold partialD
  rw [fderiv_fun_sub (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  rfl

/-- Cancellation of the added flux by commutation of stationary mixed partials. -/
theorem null_divergence (hc : ∀ b, ContDiff ℝ ∞ (C b)) (x : Space) (b : Index) :
    (∑ i : Fin 3, partialD i.succ (nullFlux C i b) x) = 0 := by
  let T := fun y => ∑ j : Fin 3, partialD j.succ (C j.succ) y
  have ht : ContDiff ℝ ∞ T :=
    ContDiff.sum fun j _ => smooth_stationary_partial (hc j.succ) j.succ
  have he (i : Fin 3) : partialD i.succ (nullFlux C i b) x =
      partialD b (partialD i.succ (C i.succ)) x -
        if i.succ = b then partialD b T x else 0 := by
    rw [← direction_swap (hc i.succ) i.succ b]
    unfold nullFlux
    by_cases h : i.succ = b
    · subst b
      simpa only [ite_true] using
        partial_sub (smooth_stationary_partial (hc i.succ) i.succ) ht i.succ x
    simp [h]
  have hs : (∑ i : Fin 3, partialD b (partialD i.succ (C i.succ)) x) = partialD b T x := by
    have hd : HasFDerivAt T
        (∑ i : Fin 3, fderiv ℝ (partialD i.succ (C i.succ)) x) x :=
      HasFDerivAt.fun_sum fun i _ =>
        ((smooth_stationary_partial (hc i.succ) i.succ).differentiable (by simp) x).hasFDerivAt
    simp only [partialD,hd.fderiv,sum_apply]
  simp only [he,Finset.sum_sub_distrib,hs]
  cases b using Fin.cases with
  | zero => simp [stationary_zero]
  | succ j => simp

variable {F : Dust.Fields}
variable (hg : ∀ i j, ContDiff ℝ ∞ (fun x => F.g x i j))
    (hi : ∀ i j, ContDiff ℝ ∞ (fun x => F.gi x i j))
include hg hi

theorem smooth_covector (b : Index) : ContDiff ℝ ∞ (F.gaugeCovector b) := by
  have h (k : Index) : ContDiff ℝ ∞ (F.contracted k) := by
    unfold Dust.Fields.contracted
    exact ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
      (hi i j).mul (connMat_smooth hg hi i k j)
  unfold Dust.Fields.gaugeCovector lower
  exact ContDiff.sum fun j _ => (hg b j).mul (h j)

theorem smooth_corrected (i : Fin 3) (b : Index) : ContDiff ℝ ∞ (correctedFlux F i b) :=
  (contDiff_const.mul (smooth_gauge_lift hg hi i.succ b)).sub
    (smooth_nullFlux (smooth_covector hg hi) i b)

theorem flux_divergence
    (h : ∀ x b, F.divUpper (F.traceLift F.gaugeCorrection) b x = 0)
    (x : Space) (b : Index) :
    (∑ i : Fin 3, partialD i.succ (correctedFlux F i b) x) = connectionSource F b x := by
  have he (i : Fin 3) : partialD i.succ (correctedFlux F i b) x =
      (2 * Dust.flat b b) * partialD i.succ (F.traceLift F.gaugeCorrection i.succ b) x -
      partialD i.succ (nullFlux F.gaugeCovector i b) x := by
    have ht := smooth_gauge_lift hg hi i.succ b
    have hn := smooth_nullFlux (smooth_covector hg hi) i b
    unfold correctedFlux
    rw [partial_sub ((contDiff_const (c:=2 * Dust.flat b b)).mul ht) hn,
      slot_product contDiff_const ht]
    simp [partialD]
  simp only [he,Finset.sum_sub_distrib,null_divergence (smooth_covector hg hi),sub_zero,
    ← Finset.mul_sum]
  have hb := h x b
  rw [Dust.Fields.divUpper,Finset.sum_add_distrib,Fin.sum_univ_succ,stationary_zero,zero_add] at hb
  rw [eq_neg_of_add_eq_zero_left hb,mul_neg,connectionSource,neg_mul]

end Dust.Spectral
