import Ring.SpaceLift
import Ring.PhysicalWeak

noncomputable section
open MeasureTheory
open scoped ContDiff
namespace Dust.Spectral.Spatial

def spaceTest (φ : Domain → ℝ) (x : Space) := φ (WithLp.toLp 2 x)

theorem spaceTest_compact {φ : Domain → ℝ} (hc : HasCompactSupport φ) :
    HasCompactSupport (spaceTest φ) :=
  hc.comp_homeomorph (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toHomeomorph

theorem spaceTest_smooth {φ : Domain → ℝ} (hd : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (spaceTest φ) :=
  hd.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff

theorem spaceTest_partial (φ : Domain → ℝ) (hd : ContDiff ℝ ∞ φ) (i : Fin 3) (p : Domain) :
    partialD i.succ (spaceTest φ) p.ofLp = fderiv ℝ φ p (axes i) := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap
  have h : L (spacePart (basis i.succ)) = axes i := by
    ext j
    simp [L,spacePart,basis,axes,EuclideanSpace.basisFun_apply,Pi.single_apply]
  change fderiv ℝ (φ ∘ L) p.ofLp (spacePart (basis i.succ)) = _
  rw [fderiv_comp _ (hd.differentiable (by simp) _) (L.differentiable _),
    L.fderiv,ContinuousLinearMap.comp_apply,h]
  rfl

theorem spaceTest_integral (f : Space → ℝ) : (∫ p : Domain, f p.ofLp) = ∫ x, f x :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).integral_comp' f

end Dust.Spectral.Spatial
