import Ring.SpatialClassical

noncomputable section
open MeasureTheory
open scoped ContDiff
namespace Dust.Spectral.Spatial

/-- The represented distributional derivative agrees with the classical
coordinate derivative for compactly supported C¹ data. -/
theorem classical_derivative {f : Space → ℝ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (i : Fin 3) {x y : Coeff}
    (hx : x =ᵐ[volume] fun p : Domain => (f p.ofLp : ℂ))
    (hy : y =ᵐ[volume] fun p : Domain => (partialD i.succ f p.ofLp : ℂ)) :
    D i (represent 0 x) = represent 0 y := by
  apply test_ext
  intro φ hk hd
  rw [real_deriv hx hk hd i,real_eval hy hk hd,← Complex.ofReal_neg]
  have hφ : ContDiff ℝ 1 (spaceTest φ) := (spaceTest_smooth hd).of_le (by simp)
  have h := shifted_parts hφ hf hc i 0
  simp only [neg_zero,add_zero] at h
  rw [← h]
  exact congrArg Complex.ofReal (integral_congr_ae (.of_forall fun _ => mul_comm _ _))

end Dust.Spectral.Spatial
