import Ring.SobolevEmbed

noncomputable section
open MeasureTheory TemperedDistribution
open scoped ContDiff
namespace Dust.Spectral

/-- Smooth compactly supported functions have a coordinate whose continuous
representative recovers the original function at every point. -/
theorem smooth_coord {s : ℝ} (hs : 1 < s) {f : Plane → ℂ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) : ∃ x : Coeff, ∀ p, sobolevEmbed hs x p = f p := by
  let g := hc.toSchwartzMap hf
  obtain ⟨x,hx⟩ := g.memSobolev (s := s) (p := 2)
  have h : represent s x = ((g : Coeff) : Field) := by
    rw [Lp.toTemperedDistribution_toLp_eq]
    exact (represented s x _).mpr hx
  have ha : (sobolevEmbed hs x : Plane → ℂ) =ᵐ[volume] f :=
    (sobolevEmbed_ae hs x _ h).symm.trans (g.coeFn_toLp two_ne_zero volume)
  exact ⟨x, congrFun ((Continuous.ae_eq_iff_eq volume (sobolevEmbed hs x).continuous
    hf.continuous).mp ha)⟩

end Dust.Spectral
#print axioms Dust.Spectral.smooth_coord
