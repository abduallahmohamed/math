import Ring.FreeSlicePair
import Ring.FreeSlice
import Ring.FreeViaLower

noncomputable section
open Dust.Finite Filter Topology Set
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 220000
set_option synthInstance.maxSize 4096

variable {s ε : ℝ} {Y : XY → XY} {hs : 3/2 < s-1} {bb : 1 < s-1} {k : 1 < s}
    {z : StateAt k}
    {W : FreeState bb → XY → XY} {v : FreeState bb → Motion hs}
    {φ : FreeState bb → SourceArray hs 8} {K : FreeState bb → DiskVector k}
    {bc : 1 < (4:ℝ)-1} {l : 1 < (4:ℝ)}
    {Z : FreeState bc → XY → XY} {u : FreeState bc → Motion fourthOrder}
    {ψ : FreeState bc → SourceArray fourthOrder 8} {L : FreeState bc → DiskVector l}

private theorem proj_time {t : ℝ} {j : 1 < t} (h : t ≤ s) (y : ℝ × StateAt k) :
    (stateProjection k j h y).2.2 = y.2.2 := by
  rw [stateProjection_apply]
  exact lower_t k j h y.2

private theorem proj_delta {t : ℝ} {j : 1 < t} (h : t ≤ s) (y : ℝ × StateAt k) :
    (stateProjection k j h y).1 = y.1 := by
  rw [stateProjection_apply]

variable {t : ℝ} {ht : 3/2 < t-1} {bd : 1 < t-1} {j : 1 < t}
    {X : FreeState bd → XY → XY} {v' : FreeState bd → Motion ht}
    {φ' : FreeState bd → SourceArray ht 8} {N : FreeState bd → DiskVector j}

private theorem slice_twice (h : t ≤ s) (g : 4 ≤ t) (y : ℝ × StateAt k) (q : FreeArgs bc) :
    freeSlice bc L (stateProjection j l g (stateProjection k j h y)) q =
      freeSlice bc L (stateProjection k l (g.trans h) y) q := by
  rw [freeSlice_projection,freeSlice_projection,proj_delta,proj_time]

theorem FreeModel.slice_projected (h : t ≤ s) (ha : 5 ≤ t)
    (n : FreeModel ht bd ε Y (lowerState k j h z) X v' φ' N)
    (o : FreeModel fourthOrder bc ε Y (lowerState k l (by linarith) z) Z u ψ L)
    (he : ε ∈ Ioc (0:ℝ) (1/24)) (hp : 0 < z.2) :
    ∀ᶠ y in 𝓝 ((0:ℝ),z), ∀ᶠ q in 𝓝 (graphInput bd (stateProjection k j h y).2.1),
      freeSlice bc L (stateProjection k l (by linarith) y) (freeLower bd bc (by linarith) q) =
      lowerVector j l (by linarith) (freeSlice bd N (stateProjection k j h y) q) := by
  have g : 4 ≤ t := by linarith
  let P := fun w : StateAt l => FreeModel fourthOrder bc ε Y w Z u ψ L
  have o' : P (lowerState j l g (lowerState k j h z)) :=
    Eq.mpr (congrArg P (lowerState_trans k j l h g z)) o
  have G := FreeModel.slice_pair ha n o' he (by rw [lower_t]; exact hp)
  have htend := (stateProjection k j h).continuous.tendsto ((0:ℝ),z)
  rw [stateProjection_apply] at htend
  filter_upwards [htend.eventually G] with y gy
  change ∀ᶠ q in 𝓝 (graphInput bd (stateProjection k j h y).2.1), _ at gy
  filter_upwards [gy] with q hq
  exact (slice_twice (L := L) (j := j) h g y (freeLower bd bc g q)).symm.trans hq

end Dust.Spectral.Spatial
