import Ring.SpatialLocalRep

open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 650000

theorem scalar_contDiff {s : ℝ} {n : ℕ} (hs : 3/2 < s - n) (a : Coeff) :
    ContDiff ℝ n (scalar (show 3/2 < s by linarith [Nat.cast_nonneg (α := ℝ) n]) a) := by
  induction n generalizing s a with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact scalar_continuous _ _
  | succ n ih =>
    have h : 3/2 < s-1-n := by push_cast at hs; linarith
    have ht : 3/2 < s-1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    let f := scalar (show 3/2 < s by linarith) a
    have hg (i : Fin 3) : ContDiff ℝ n (partialD i.succ f) := by
      rw [show partialD i.succ f = scalar ht (diff s i a) from funext (scalar_partial ht a i)]
      exact ih h _
    change ContDiff ℝ (↑(n+1 : ℕ)) f
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨(scalar_c1 ht a).differentiable one_ne_zero,by simp,?_⟩
    have he : fderiv ℝ f = fun x => ∑ i : Fin 3, partialD i.succ f x •
        (ContinuousLinearMap.proj i : Space →L[ℝ] ℝ) := by
      funext x
      ext v
      rw [direction_spatial]
      simp [Fin.sum_univ_three,mul_comm]
    rw [he]
    simp only [Fin.sum_univ_three]
    fun_prop

theorem rep_contDiff {s : ℝ} {n : ℕ} {a : Coeff} {f : Space → ℝ}
    (h : LocalRep s a f) (hs : 3/2 < s - n) (hf : Continuous f) : ContDiff ℝ n f := by
  have ht : 3/2 < s := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have he : scalar ht a = f := by
    funext p
    rw [scalar,rep_value h ht hf,Complex.ofReal_re]
  rw [← he]
  exact scalar_contDiff hs a

theorem rep_cfour {a : Coeff} {f : Space → ℝ} (h : LocalRep 7 a f)
    (hf : Continuous f) : ContDiff ℝ 4 f := by
  simpa using rep_contDiff (n := 4) h (by norm_num) hf

end Dust.Spectral.Spatial
