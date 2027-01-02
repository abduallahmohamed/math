import Ring.ShellFamily
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 220000

open Filter Topology
variable {s : ℝ}

def shellSamples (hs : 3/2 < s-1) (z : Motion hs × spatialAmp × Shells) : Samples :=
  (movingNewton (canonicalChart hs) (z.1,z.2.1),
    fun i => movingGradient (canonicalChart hs) i (z.1,z.2.1),z.2.2)

theorem shellSamples_smooth (hs : 3/2 < s-1) (b : spatialAmp) (a : Shells) :
    ContDiffAt ℝ ∞ (shellSamples hs) (0,b,a) := by
  let K := fun z : Motion hs × spatialAmp × Shells => (z.1,z.2.1)
  have hk : ContDiffAt ℝ ∞ K (0,b,a) := by unfold K; fun_prop
  unfold shellSamples
  apply ContDiffAt.prodMk
  · exact (movingNewton_smooth (canonicalChart hs) b).comp (f := K) (0,b,a) hk
  apply ContDiffAt.prodMk
  · exact contDiffAt_pi.mpr fun i =>
      (movingGradient_smooth (canonicalChart hs) i b).comp (f := K) (0,b,a) hk
  · exact contDiffAt_snd.comp _ contDiffAt_snd

def FixedBand (hs : 3/2 < s-1) (R : ℕ → ℝ) (u : Motion hs) :=
  ∀ j x, x ∈ band → movedPoint (canonicalChart hs) u (R j • x) = R j • x

def SourceBands (hs : 3/2 < s-1) (R : ℕ → ℝ) (b : spatialAmp) (a : Shells) :=
  ∀ j (p : Domain), p.ofLp ∈ band → sobolevEmbed hs (a j) p =
    (rescale 4 (R j) (fun x => massWeight x * b x) p.ofLp : ℂ)

theorem moving_bands (hs : 3/2 < s-1) (R : ℕ → ℝ) :
    ∀ᶠ u in 𝓝 (0 : Motion hs), FixedBand hs R u →
    ∀ (b : sourceSpace hs) (a : Shells), SourceBands hs R b.val.1 a →
      ∀ j, ShellData hs (R j) (sampleAt j (shellSamples hs (u,b.val.1,a)))
        (physicalNewton (movingDensity (canonicalChart hs) u b.val.1)) := by
  filter_upwards [moving_physical (canonicalChart hs),classical_poisson hs,
    movingDensity_apply (canonicalChart hs)] with u hp hl hd
  intro hu b a ha j
  obtain ⟨hc,he⟩ := hl b
  refine ⟨hc,fun x hx => ?_,fun i x hx => ?_,fun p h => ?_⟩
  · have e := ((hp b.val.1).2 (R j • x)).1
    rw [hu j x hx] at e
    exact e
  · have e := ((hp b.val.1).2 (R j • x)).2 i
    rw [hu j x hx] at e
    exact e
  · have hv := hd b.val.1 (R j • p.ofLp)
    rw [hu j _ h] at hv
    rw [he,rescale,hv]
    exact ha j p h

end Dust.Spectral.Spatial
