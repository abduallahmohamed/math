import Ring.PhysicalCurl
import Ring.MovePairing
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ContDiff BoundedContinuousFunction
namespace Dust.Spectral
set_option maxHeartbeats 1000000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def pulledGrad (L : SpaceChange E) (v : E) (b : spatialAmp) (k : Fin 3) :=
  partialD k.succ (physicalNewton (movingDensity L v b)) ∘ movedPoint L v

def ChartLaw (P : Space → Space) (G : Fin 3 → Space → ℝ) (b : Space → ℝ) :=
  ∀ φ : Space → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
    (∑ k, chartPair P k (G k) φ) = -(∫ x, (fderiv ℝ P x).det * b x * φ x) ∧
    ∀ i j, chartPair P j (G i) φ = chartPair P i (G j) φ

theorem moved_law (L : SpaceChange E) :
    ∀ᶠ v in 𝓝 (0:E), ∀ b : spatialAmp,
      ChartLaw (movedPoint L v) (pulledGrad L v b) (fun x => massWeight x * b x) := by
  filter_upwards [moved_test L,moved_pairing L,moving_physical L,moving_decay L,
    moved_integral L,movingDensity_apply L] with v ht hp hn hd hi hb
  intro b φ hφ hs
  obtain ⟨ψ,hψ,hk,rfl⟩ := ht φ hφ hs
  obtain ⟨mb,C,hc,hw⟩ := hd b
  have h (i j : Fin 3) := hp j _ ψ (partial_continuous (hn b).1 i) hψ hs
  unfold pulledGrad
  constructor
  · simp_rw [h]
    rw [physical_div hc mb hw hψ hk,hi (fun y => movingDensity L v b y * ψ y)]
    simp only [hb,Function.comp_apply,mul_assoc]
  intro i j
  rw [h,h]
  exact physical_curl (hn b).1 hψ hk i j

end Dust.Spectral
