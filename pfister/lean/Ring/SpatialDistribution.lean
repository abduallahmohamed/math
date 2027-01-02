import Ring.SpatialLaw
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport

noncomputable section
open scoped SchwartzMap ContDiff
namespace Dust.Spectral.Spatial

def realTest (φ : Domain → ℝ) (hs : HasCompactSupport φ) (hd : ContDiff ℝ ∞ φ) :
    𝓢(Domain, ℂ) :=
  (hs.comp_left (show Complex.ofRealCLM 0 = 0 from rfl)).toSchwartzMap
    (show ContDiff ℝ ∞ (Complex.ofRealCLM ∘ φ) by fun_prop)

/-- Equality on real compactly supported tests determines a complex tempered distribution. -/
theorem test_ext {f g : Field} (h : ∀ φ : Domain → ℝ, ∀ hs : HasCompactSupport φ,
    ∀ hd : ContDiff ℝ ∞ φ, f (realTest φ hs hd) = g (realTest φ hs hd)) : f = g := by
  have he : Set.EqOn f g {ψ : 𝓢(Domain, ℂ) | HasCompactSupport (ψ : Domain → ℂ)} := by
    intro ψ hψ
    change HasCompactSupport (ψ : Domain → ℂ) at hψ
    let u := Complex.reCLM ∘ ψ
    let v := Complex.imCLM ∘ ψ
    have hu : HasCompactSupport u := hψ.comp_left (show Complex.reCLM 0 = 0 from rfl)
    have hv : HasCompactSupport v := hψ.comp_left (show Complex.imCLM 0 = 0 from rfl)
    have du : ContDiff ℝ ∞ u := Complex.reCLM.contDiff.comp (ψ.smooth ⊤)
    have dv : ContDiff ℝ ∞ v := Complex.imCLM.contDiff.comp (ψ.smooth ⊤)
    have hd : ψ = realTest u hu du + Complex.I • realTest v hv dv := by
      ext1 x
      change ψ x = ((ψ x).re : ℂ) + Complex.I * ((ψ x).im : ℂ)
      rw [mul_comm,Complex.re_add_im]
    rw [hd,map_add,map_smul,h u hu du,h v hv dv,map_add,map_smul]
  ext1 ψ
  exact he.closure f.continuous g.continuous (SchwartzMap.dense_hasCompactSupport ψ)

end Dust.Spectral.Spatial
