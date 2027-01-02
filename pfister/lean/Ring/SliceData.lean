import Ring.FreeJoint
import Ring.FreeTraceUnique
import Ring.FreeViaLower
noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
variable {s a b ε : ℝ} {bs : 1 < s-1} {ba : 1 < a-1} {bb : 1 < b-1}
    {k : 1 < s} {i : 1 < a} {j : 1 < b} {U G Y : XY → XY}

def ReadsKick (bb : 1 < b-1) (f : FreeArgs bb → DiskVector j) (U G : XY → XY) : Prop :=
  ∀ x, rad x < 2 → ∀ᶠ p in 𝓝 (0:XY), ∀ q, FreeTrace bb U p q →
    vectorValue j (f q) x = G (x+p)

def SliceData (bb : 1 < b-1) (M : StateMap j) (y : ℝ × StateAt j)
    (f : FreeArgs bb → DiskVector j) : Prop :=
  ContDiffAt ℝ ∞ f (graphInput bb y.2.1) ∧ DifferentiableAt ℝ M y ∧
    ∀ᶠ z in 𝓝 y.2.1, ∀ x ∈ closedRegion 2,
      vectorValue j (M (y.1,z,y.2.2)).1.val x =
        speedSq x • (vectorValue j z.val.2 x - x) + vectorValue j (f (graphInput bb z)) x

variable {f : FreeArgs bb → DiskVector j} {g : FreeArgs ba → DiskVector i}
    {y : ℝ × StateAt j} {M : StateMap j}

theorem SliceData.force (h : b ≤ a) (hf : SliceData bb M y f)
    {r : FreeArgs ba} (hq : FreeTrace bb U 0 (graphInput bb y.2.1)) (hr : FreeTrace ba U 0 r)
    (hg : ContDiffAt ℝ ∞ g r) (hc : ∀ᶠ w in 𝓝 r, f (freeLower ba bb h w) = lowerVector i j h (g w))
    (hv : ReadsKick bb f U G) :
    FreeForce ba bb h (stateOutput j M y) U G := by
  refine ⟨f,g,hv,?_⟩
  intro q t hq' ht
  rw [hq'.unique hq,ht.unique hr]
  exact ⟨hf.1,hg,hc,free_graph_derivative bb hf.2.1 hf.1 hf.2.2⟩

theorem ReadsKick.lower (h : b ≤ a) (hg : ReadsKick ba g U G)
    {T : XY → FreeArgs ba} (ht : ContinuousAt T 0)
    (hT : ∀ᶠ p in 𝓝 (0:XY), FreeTrace ba U p (T p))
    (hc : ∀ᶠ w in 𝓝 (T 0), f (freeLower ba bb h w) = lowerVector i j h (g w)) :
    ReadsKick bb f U G := by
  intro x hx
  filter_upwards [hg x hx,hT,ht.eventually hc] with p hp htp he
  intro q hq
  rw [hq.unique (htp.lower bb h),he,lowerVector_value i j h (g (T p)) ((arc_disk (by norm_num)).mpr hx.le)]
  exact hp _ htp

end Dust.Spectral.Spatial
