import Ring.BandExtension

noncomputable section
open Dust.Finite
open scoped ContDiff
namespace Dust.Spectral

/-- Pullback by the plane coordinates contributes one operator norm per slot.
The real-to-complex inclusion preserves the derivative norm. -/
theorem plane_bound (n : ℕ) (f : XY → ℝ) (hf : ContDiff ℝ ∞ f) (p : Plane) :
    ‖iteratedFDeriv ℝ n (fun x : Plane => (↑(f (xy x)) : ℂ)) p‖ ≤
      ‖iteratedFDeriv ℝ n f (xy p)‖ * (‖(xy : Plane →L[ℝ] XY)‖ ^ n) := by
  let L : Plane →L[ℝ] XY := xy
  change ‖iteratedFDeriv ℝ n (Complex.ofRealLI ∘ (f ∘ L)) p‖ ≤ _
  rw [Complex.ofRealLI.norm_iteratedFDeriv_comp_left
      (hf.comp L.contDiff).contDiffAt (by simp),
    L.iteratedFDeriv_comp_right hf p (by simp)]
  simpa [L] using (iteratedFDeriv ℝ n f (L p)).norm_compContinuousLinearMap_le
    (fun _ : Fin n => L)

end Dust.Spectral
#print axioms Dust.Spectral.plane_bound
