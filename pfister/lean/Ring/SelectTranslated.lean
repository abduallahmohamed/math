import Ring.SelectTube
import Ring.FreeLowerLaw
noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 900000

variable {s ε : ℝ} {hs : 3/2 < s-1}
    {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {x : E} {p : P} {ι : P → E} {W : E → XY → XY} {Z : P → XY → XY}
    {δ τ : E → ℝ} {v : E → Motion fourthOrder} {u : P → Motion hs}
    {ψ : E → SourceArray fourthOrder 8} {φ : P → SourceArray hs 8}




theorem SolvedTube.translated_field [CompleteSpace E]
    (low : SolvedTube fourthOrder 8 ε x W δ τ v ψ)
    (he : ε ∈ Ioc (0:ℝ) (1/24))
    (hd : ContDiffAt ℝ ∞ δ x) (h0 : δ x = 0)
    (hl : ContDiffAt ℝ ∞ (fun y => Real.sqrt (τ y / ε)) x)
    (ha : 5 ≤ s) (hu : LocalMotion hs 8 p u) (hφ : ContDiffAt ℝ ∞ φ p)
    (hbase : branchMetric hs 8 0 (φ p) = sourceLimit ε (W x)) :
    ∀ᶠ y in 𝓝 (p,x), ∀ {b : ℝ} {bb : 1 < b-1} (q : FreeArgs bb) (U Y : XY → XY) (t : XY),
      rad t ≤ 1/2 → ChartOK Y → EqOn Y (freePosition bb q) (closedRegion 2) →
      EqOn U (W y.2) (closedRegion 2) → FreeTrace bb U t q →
      let B := branchMetric hs 8 (u y.1) (φ y.1)
      let C := branchMetric fourthOrder 8 (v y.2) (ψ y.2)
      FreeLaw bb (δ y.2) ε (τ y.2) Y q B → B = C ∧
        ∀ a, rad a < 2 → rad (a+t) < 2 →
          independentKick (δ y.2) ε (τ y.2) Y (freeVelocity bb q) (poissonMetric B) a =
          kickForce (δ y.2) ε (τ y.2) (W y.2) (poissonMetric C) 0 (a+t) := by
  have ts : Tendsto Prod.snd (𝓝 (p,x)) (𝓝 x) := continuousAt_snd
  filter_upwards [low.select_from he hd h0 hl ha hu hφ hbase,ts.eventually low.labels]
    with y hy hw
  intro b bb q U Y t ht hY hc heq hq B C hB
  have eq : B = C := hy ((free_law_iff he hY ⟨hw.1,hw.2.1⟩ heq hq hc ht _ _ B).mp hB)
  refine ⟨eq,?_⟩
  intro a hx hp
  rw [eq]
  exact free_kick_shift heq hq hc hx hp _ _ _ _

end Dust.Spectral.Spatial
