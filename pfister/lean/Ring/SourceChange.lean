import Ring.LowerGeometry
import Ring.JointInverse
import Ring.LapTube
import Ring.CompactCorrection
noncomputable section
open Dust.Finite Dust.Clock MeasureTheory Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 430000
variable {s ε : ℝ} {Y : XY → XY}

variable {r t : ℝ} {hs : 3/2 < s-1} {ht : 3/2 < t-1}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {u : E → Motion hs} {W : E → XY → XY} {δ τ : E → ℝ}
  {a : SourceArray hs r}

theorem small_change {f : E → Space → ℝ}
    (hd : ∀ p, ContDiffAt ℝ 2 (Function.uncurry f) (x,p))
    (hz : f x = 0) (ho : ∀ᶠ y in 𝓝 x, ∀ p, 4 ≤ radial p → f y p = 0) :
    ∃ A : E → weightedSource thirdOrder 8, Tendsto A (𝓝 x) (𝓝 0) ∧
      ∀ᶠ y in 𝓝 x, sourceField (amplitude thirdOrder 8 (A y)) = f y := by
  apply compact_correction
  · filter_upwards [lap_tube hd hz 1 one_pos,ho] with y hy h
    refine ⟨contDiff_iff_contDiffAt.mpr ?_,h⟩
    intro p
    rcases le_or_gt (radial p) 8 with hp | hp
    · exact (hy p hp).1
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [radial_cont.continuousAt.eventually (lt_mem_nhds hp)] with q hq
    exact h q (le_trans (by norm_num) hq.le)
  intro η hη
  filter_upwards [lap_tube hd hz η hη] with y hy
  exact fun p hp => (hy p hp).2

def chartChange (hs : 3/2 < s-1) (ht : 3/2 < t-1) (v : Motion hs)
    (w : Motion ht) (p : Space) : Space :=
  Function.invFun (movedPoint (canonicalChart hs) v) (movedPoint (canonicalChart ht) w p)

theorem change_fixed {v : E → Motion ht}
    (hu : LocalMotion hs 8 x u) (hv : LocalMotion ht 8 x v) :
    ∀ᶠ y in 𝓝 x, ∀ p, 4 ≤ radial p → chartChange hs ht (u y) (v y) p = p := by
  have h0 : Tendsto u (𝓝 x) (𝓝 0) := hu.2.1 ▸ hu.1.continuousAt.tendsto
  filter_upwards [hu.2.2,hv.2.2,h0.eventually (moved_regular (canonicalChart hs))] with y h k m
  intro p hp
  have he : movedPoint (canonicalChart ht) (v y) p = movedPoint (canonicalChart hs) (u y) p := by
    simp only [movedPoint,h p (by linarith),k p (by linarith)]
  rw [chartChange,he]
  exact Function.leftInverse_invFun m.1.1 p

theorem change_zero (hs : 3/2 < s-1) (ht : 3/2 < t-1) (p : Space) :
    chartChange hs ht 0 0 p = p := by
  have hm : movedPoint (canonicalChart ht) 0 p = movedPoint (canonicalChart hs) 0 p := by
    simp [movedPoint]
  rw [chartChange,hm]
  exact Function.leftInverse_invFun (moved_regular (canonicalChart hs)).self_of_nhds.1.1 p

end Dust.Spectral.Spatial
