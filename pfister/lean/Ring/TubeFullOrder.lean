import Ring.TubeFrame
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 900000

open Filter Topology
variable {s : ℝ}

open Dust.Finite Dust.Clock
variable {r ε : ℝ} {hs : 3/2 < s-1} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {u : E → Motion hs} {W : E → XY → XY} {δ t : E → ℝ} {a : SourceArray hs r}

variable {b : E → SourceArray hs r}

variable (hr : 4 ≤ r) (he : ε ∈ Set.Ioc (0:ℝ) (1/24)) (hy : BaselineChart (W x))
    (hu : LocalMotion hs r x u) (hw : TubeLabels hs x u ε W)
    (hb : ContDiffAt ℝ ∞ b x)
    (hc : ∀ᶠ y in 𝓝 x, ClassicalSource (branchMetric hs r (u y) (b y)))
include hr he hy hu hw hb hc

theorem onRing_full_order (i j : Index) :
    LabelPatch (by linarith : 3/2 < s) r x ε (W x) (fun y z =>
      onRing ε (W y) (physicalBranch hs r (u y) (b y)) z i j) := by
  obtain ⟨R,hd,hk,hR⟩ := tube_frame he hy hw
  have h := tube_rep_sum fun l => tube_rep_sum fun m =>
    ((tube_metric_rep he hy hu hb l m).mul_cut (hd j m) (hk j m)).mul_cut (hd i l) (hk i l)
  apply h.label hr he hy
  filter_upwards [hR,hc] with y h1 h2
  intro p hp
  obtain ⟨θ,hp',hθ⟩ := h1 p hp
  let q := atMeridian ε (W y) (tubeLabel ε (W x) p)
  have ha : AxialMetric (physicalBranch hs r (u y) (b y)) := h2.2.1.2
  have hval := ha θ q (basis i) (basis j)
  change spin θ q = _ at hp'
  rw [hp',pairing_basis] at hval
  refine Eq.trans ?_ hval
  unfold pairing
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
  rw [hθ,hθ]
  ring

theorem onRing_jet_full_order (a i j : Index) :
    LabelPatch (by linarith : 3/2 < s) r x ε (W x) (fun y z =>
      partialD a (fun q => physicalBranch hs r (u y) (b y) q i j)
        (atMeridian ε (W y) z)) := by
  obtain ⟨R,hd,hk,hR⟩ := tube_frame he hy hw
  have h := tube_rep_sum fun k => tube_rep_sum fun l => tube_rep_sum fun m =>
    (((tube_jet_rep hu hb k l m ε (W x)).mul_cut (hd j m) (hk j m)).mul_cut
      (hd i l) (hk i l)).mul_cut (hd a k) (hk a k)
  apply h.label hr he hy
  filter_upwards [hR,hc] with y h1 h2
  intro p hp
  obtain ⟨θ,hp',hθ⟩ := h1 p hp
  have ha : AxialMetric (physicalBranch hs r (u y) (b y)) := h2.2.1.2
  have hval := spin_jet_one ha (fun k l => (h2.2.2 k l).1) θ
    (atMeridian ε (W y) (tubeLabel ε (W x) p)) a i j
  rw [hp'] at hval
  simp only [hθ]
  exact hval

end Dust.Spectral.Spatial
