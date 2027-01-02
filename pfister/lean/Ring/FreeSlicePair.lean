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

theorem freeSlice_projection {t : ℝ} {j : 1 < t} {bd : 1 < t-1}
    (h : t ≤ s) (M : FreeState bd → DiskVector j) (y : ℝ × StateAt k) (q : FreeArgs bd) :
    freeSlice bd M (stateProjection k j h y) q = M (y.1,q,y.2.2) := by
  unfold freeSlice
  rw [proj_delta,proj_time]

private theorem lower_graph_input {t : ℝ} {j : 1 < t} {bd : 1 < t-1}
    (h : t ≤ s) (ht : 1 < t-2) (y : StateAt k) :
    freeLower bb bd h (graphInput bb y.1) = graphInput bd (lowerState k j h y).1 :=
  graphInput_lower bb bd h ht y.1

theorem FreeModel.slice_pair (ha : 5 ≤ s)
    (m : FreeModel hs bb ε Y z W v φ K)
    (n : FreeModel fourthOrder bc ε Y (lowerState k l (by linarith) z) Z u ψ L)
    (he : ε ∈ Ioc (0:ℝ) (1/24)) (hp : 0 < z.2) :
    ∀ᶠ y in 𝓝 ((0:ℝ),z), ∀ᶠ q in 𝓝 (graphInput bb y.2.1),
      freeSlice bc L (stateProjection k l (by linarith) y) (freeLower bb bc (by linarith) q) =
      lowerVector k l (by linarith) (freeSlice bb K y q) := by
  have h : 4 ≤ s := by linarith
  have H := slice_compare_of_joint (bb := bb) (bc := bc) (z := z) (w := lowerState k l h z) (K := K) (L := L) h
    (lower_graph_input (bb := bb) (bd := bc) (j := l) h (by norm_num) z) (lower_t k l h z).symm
    (FreeModel.joint ha m n he (by rw [lower_t]; exact hp))
  filter_upwards [H] with y hy
  filter_upwards [hy] with q hq
  exact (freeSlice_projection h L y (freeLower bb bc h q)).trans hq

variable {t : ℝ} {ht : 3/2 < t-1} {bd : 1 < t-1} {j : 1 < t}
    {X : FreeState bd → XY → XY} {v' : FreeState bd → Motion ht}
    {φ' : FreeState bd → SourceArray ht 8} {N : FreeState bd → DiskVector j}

private theorem project_graph (h : t ≤ s) (ha : 5 ≤ t) (y : ℝ × StateAt k) :
    graphInput bd (stateProjection k j h y).2.1 = freeLower bb bd h (graphInput bb y.2.1) := by
  rw [stateProjection_apply]
  exact (lower_graph_input (j:=j) h (by linarith) y.2).symm

private theorem slice_twice (h : t ≤ s) (g : 4 ≤ t) (y : ℝ × StateAt k) (q : FreeArgs bc) :
    freeSlice bc L (stateProjection j l g (stateProjection k j h y)) q =
      freeSlice bc L (stateProjection k l (g.trans h) y) q := by
  rw [freeSlice_projection,freeSlice_projection,proj_delta,proj_time]

theorem FreeModel.slice_adjacent (h : t ≤ s) (ha : 5 ≤ t)
    (m : FreeModel hs bb ε Y z W v φ K)
    (n : FreeModel ht bd ε Y (lowerState k j h z) X v' φ' N)
    (o : FreeModel fourthOrder bc ε Y (lowerState k l (by linarith) z) Z u ψ L)
    (he : ε ∈ Ioc (0:ℝ) (1/24)) (hp : 0 < z.2) :
    ∀ᶠ y in 𝓝 ((0:ℝ),z), ∀ᶠ q in 𝓝 (graphInput bb y.2.1),
      freeSlice bd N (stateProjection k j h y) (freeLower bb bd h q) =
      lowerVector k j h (freeSlice bb K y q) := by
  have g : 4 ≤ t := by linarith
  have H := FreeModel.slice_pair (ha.trans h) m o he hp
  let P := fun w : StateAt l => FreeModel fourthOrder bc ε Y w Z u ψ L
  have o' : P (lowerState j l g (lowerState k j h z)) :=
    Eq.mpr (congrArg P (lowerState_trans k j l h g z)) o
  have G := FreeModel.slice_pair ha n o' he (by rw [lower_t]; exact hp)
  have htend := (stateProjection k j h).continuous.tendsto ((0:ℝ),z)
  rw [stateProjection_apply] at htend
  filter_upwards [H,htend.eventually G] with y hy gy
  apply free_compat_via_lower (H := freeSlice bc L (stateProjection k l (g.trans h) y)) h g hy
  rw [← project_graph (j := j) h ha y]
  filter_upwards [gy] with q hq
  exact (slice_twice (L := L) (j := j) h g y (freeLower bd bc g q)).symm.trans hq

end Dust.Spectral.Spatial
