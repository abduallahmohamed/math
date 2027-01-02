import Ring.SpatialClassical

noncomputable section
open MeasureTheory TemperedDistribution
open scoped ContDiff
namespace Dust.Spectral.Spatial

/-- Smooth compactly supported functions have a coordinate whose continuous
representative recovers the original function at every point. -/
theorem smooth_coord {s : ℝ} (hs : 3/2 < s) {f : Domain → ℂ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) : ∃ x : Coeff, ∀ p, sobolevEmbed hs x p = f p := by
  let g := hc.toSchwartzMap hf
  obtain ⟨x,hx⟩ := g.memSobolev (s := s) (p := 2)
  have h : represent s x = ((g : Coeff) : Field) := by
    rw [Lp.toTemperedDistribution_toLp_eq]
    exact (represented s x _).mpr hx
  have ha : (sobolevEmbed hs x : Domain → ℂ) =ᵐ[volume] f :=
    (sobolevEmbed_ae hs x _ h).symm.trans (g.coeFn_toLp two_ne_zero volume)
  exact ⟨x, congrFun ((Continuous.ae_eq_iff_eq volume (sobolevEmbed hs x).continuous
    hf.continuous).mp ha)⟩

/-- A smooth, compactly supported physical cutoff acts continuously on the
three-dimensional Sobolev coefficients. -/
theorem cut_mul_exists {s : ℝ} (h : 3/2 < s) {χ : Space → ℝ} (hd : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) :
    ∃ T : Coeff →L[ℝ] Coeff, ∀ x (p : Domain), sobolevEmbed h (T x) p =
      (χ p.ofLp : ℂ) * sobolevEmbed h x p := by
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  have hf : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ χ ∘ L) :=
    Complex.ofRealCLM.contDiff.comp (hd.comp L.contDiff)
  have hk : HasCompactSupport (Complex.ofRealCLM ∘ χ ∘ L) :=
    (hc.comp_homeomorph L.toHomeomorph).comp_left rfl
  obtain ⟨a,ha⟩ := smooth_coord h hf hk
  refine ⟨strongMul h a, fun x p => ?_⟩
  rw [strongMul_apply, ha]
  rfl

end Dust.Spectral.Spatial
