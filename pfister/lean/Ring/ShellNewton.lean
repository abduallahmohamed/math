import Ring.ShellMoving
import Ring.ShellRead
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 1400000

open Filter Topology
variable {s : ℝ}

theorem shell_newton (hs : 3/2 < s-1) (R : ℕ → ℝ) (hR : ∀ j, 1 ≤ R j) :
    ∃ A : Motion hs × spatialAmp × Shells → Shells,
      (∀ b a, ContDiffAt ℝ ∞ A (0,b,a)) ∧
      ∀ᶠ u in 𝓝 (0 : Motion hs), FixedBand hs R u →
      ∀ (b : sourceSpace hs) (a : Shells), SourceBands hs R b.val.1 a →
      ∀ j (p : Domain), 1 ≤ radial p.ofLp → radial p.ofLp ≤ 4 →
        let f := physicalNewton (movingDensity (canonicalChart hs) u b.val.1)
        let c := A (u,b.val.1,a) j
        sobolevEmbed (by linarith : 3/2 < s-1+2) c p = (rescale 1 (R j) f p.ofLp : ℂ) ∧
        ∀ i : Fin 3, sobolevEmbed (by linarith : 3/2 < s-1+2-1)
          (diff (s-1+2) i c) p = (rescale 2 (R j) (partialD i.succ f) p.ofLp : ℂ) := by
  obtain ⟨χ,T,hχ,hT⟩ := shell_family hs R hR
  refine ⟨T ∘ shellSamples hs,fun b a =>
    T.contDiff.contDiffAt.comp _ (shellSamples_smooth hs b a),?_⟩
  filter_upwards [moving_bands hs R] with u hu
  intro hfix b a ha j p hl hr
  have h := hu hfix b a ha
  exact shell_read hs hχ (h j).smooth (hT _ _ h j) p hl hr

end Dust.Spectral.Spatial
