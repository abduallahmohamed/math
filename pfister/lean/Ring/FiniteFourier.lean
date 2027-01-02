import Ring.SobolevEmbed
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

noncomputable section
open LineDeriv MeasureTheory TemperedDistribution
open scoped ContDiff SchwartzMap
namespace Dust.Spectral
set_option maxHeartbeats 1000000

lemma finite_diff_field {f : Plane → ℂ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (v : Plane) {x y : Coeff}
    (hx : (x : Plane → ℂ) =ᵐ[volume] f)
    (hy : (y : Plane → ℂ) =ᵐ[volume] fun p => fderiv ℝ f p v) :
    ∂_{v} (x : Field) = (y : Field) := by
  ext1 φ
  have hφ : ContDiff ℝ 1 φ := φ.smooth 1
  have h1 : Integrable (fun p => fderiv ℝ φ p v * f p) :=
    (((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).mul hf.continuous).integrable_of_hasCompactSupport hc.mul_left
  have h2 : Integrable (fun p => φ p * fderiv ℝ f p v) :=
    (hφ.continuous.mul ((hf.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v).mul_left
  have h3 : Integrable (fun p => φ p * f p) :=
    (hφ.continuous.mul hf.continuous).integrable_of_hasCompactSupport hc.mul_left
  rw [lineDerivOp_apply_apply, Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
  calc
    _ = -(∫ p, fderiv ℝ φ p v * f p) := by
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards [hx] with p hp
      simp [hp,SchwartzMap.lineDerivOp_apply_eq_fderiv]
    _ = ∫ p, φ p * fderiv ℝ f p v := (integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      h1 h2 h3 (fun p _ => hφ.differentiable one_ne_zero p)
      (fun p _ => hf.differentiable one_ne_zero p)).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hy] with p hp
      rw [hp,smul_eq_mul]

theorem finite_regular (s : ℕ) {f : Plane → ℂ} (hf : ContDiff ℝ s f)
    (hc : HasCompactSupport f) {x : Coeff} (hx : (x : Plane → ℂ) =ᵐ[volume] f) :
    MemSobolev (s:ℝ) 2 (x : Field) := by
  have h0 : MemSobolev 0 2 (x : Field) := memSobolev_zero_iff.mpr ⟨x,rfl⟩
  induction s generalizing f x with
  | zero => simpa using h0
  | succ s ih =>
    have hp (v : Plane) : MemSobolev (s:ℝ) 2 (∂_{v} (x : Field)) := by
      have hd : ContDiff ℝ s (fun p => fderiv ℝ f p v) :=
        (hf.fderiv_right (by simp)).clm_apply contDiff_const
      have hs := hc.fderiv_apply ℝ v
      have hm : MemLp (fun p => fderiv ℝ f p v) 2 volume :=
        hd.continuous.memLp_of_hasCompactSupport hs
      rw [finite_diff_field (hf.of_le (by simp)) hc v hx hm.coeFn_toLp]
      exact ih hd hs hm.coeFn_toLp (memSobolev_zero_iff.mpr ⟨_,rfl⟩)
    refine (div_curl_gain (s+1) h0 h0 ?_ ?_).1
    · rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
      exact (hp (axes 0)).add (hp (axes 1))
    · rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
      exact (hp (axes 0)).sub (hp (axes 1))

theorem finite_coord {s : ℕ} (hs : 1 < (s:ℝ)) {f : Plane → ℂ} (hf : ContDiff ℝ s f)
    (hc : HasCompactSupport f) : ∃ x : Coeff, ∀ p, sobolevEmbed hs x p = f p := by
  have hm : MemLp f 2 volume := hf.continuous.memLp_of_hasCompactSupport hc
  obtain ⟨x,hx⟩ := finite_regular s hf hc hm.coeFn_toLp
  have h : represent (s:ℝ) x = ((hm.toLp f : Coeff) : Field) :=
    (represented (s:ℝ) x _).mpr hx
  have ha : (sobolevEmbed hs x : Plane → ℂ) =ᵐ[volume] f :=
    (sobolevEmbed_ae hs x _ h).symm.trans hm.coeFn_toLp
  exact ⟨x, congrFun ((Continuous.ae_eq_iff_eq volume (sobolevEmbed hs x).continuous
    hf.continuous).mp ha)⟩

end Dust.Spectral
