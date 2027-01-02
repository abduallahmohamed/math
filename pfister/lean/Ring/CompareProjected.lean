import Ring.CompareOrders
noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 900000

variable {t : ℝ} {kt : 3/2 < t-1} {s ε : ℝ} {hs : 3/2 < s-1}
    {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {x : E} {p : P} {ι : P → E} {W : E → XY → XY} {Z : P → XY → XY}
    {δ τ : E → ℝ} {v : E → Motion kt} {u : P → Motion hs}
    {ψ : E → SourceArray kt 8} {φ : P → SourceArray hs 8}

/-- Compare the physical sources after expressing both solutions in the
same third-order chart. Only the labels on the disk have to agree. -/
theorem compare_projected [CompleteSpace E] (hk : t = 4)
    {α β : P → ℝ} (hδ : δ ∘ ι = α) (hτ : τ ∘ ι = β)
    (low : SolvedTube kt 8 ε x W δ τ v ψ)
    (high : SolvedTube hs 8 ε p Z α β u φ)
    (hi : ContDiffAt ℝ ∞ ι p) (hι : ι p = x)
    (hbase : Z p = W x) (heq : ∀ y, EqOn (Z y) (W (ι y)) (closedRegion 2))
    (ha : 5 ≤ s) (he : ε ∈ Ioc (0:ℝ) (1/24))
    (hd : ContDiffAt ℝ ∞ δ x) (h0 : δ x = 0)
    (hl : ContDiffAt ℝ ∞ (fun y => Real.sqrt (τ y / ε)) x) :
    ∀ᶠ y in 𝓝 p, branchMetric hs 8 (u y) (φ y) =
      branchMetric kt 8 (v (ι y)) (ψ (ι y)) := by
  subst t α β
  exact compare_orders low high hi hι hbase heq ha he hd h0 hl

end Dust.Spectral.Spatial
