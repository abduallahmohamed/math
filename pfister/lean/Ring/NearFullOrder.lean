import Ring.NearCompactNewton
import Ring.TubeFullOrder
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


section
variable (hu : LocalMotion hs r x u)
    (hdu : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ u z)
    (hb : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ b z)

include hdu hb in
theorem near_shell_input (i j : Index) :
    ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ (fun y => (u y,(b y i j).val.1)) z := by
  have hf : ContDiff ℝ ∞ (forgetShells hs r) := by unfold forgetShells; fun_prop
  filter_upwards [hdu,hb] with z huz hbz
  exact hf.contDiffAt.comp (f := fun y => (u y,b y i j)) z
    (huz.prodMk (contDiffAt_pi.mp (contDiffAt_pi.mp hbz i) j))

include hu hdu hb

theorem near_tube_metric_rep (he : ε ∈ Set.Ioc (0:ℝ) (1/24)) (hy : BaselineChart (W x)) (i j : Index) :
    ∀ᶠ z in 𝓝 x, TubeRep (by linarith : 3/2 < s) z ε (W x) (fun y p =>
      physicalBranch hs r (u y) (b y) (movedPoint (canonicalChart hs) (u y) p) i j) := by
  obtain ⟨χ,hχ,_⟩ := ball_cut (by norm_num : (0:ℝ) < 4)
  obtain ⟨A,ha,hA⟩ := near_compact_newton hs χ
  let B := fun y => (u y,(b y i j).val.1)
  have hB := near_shell_input hdu hb i j
  have ht : Tendsto B (𝓝 x) (𝓝 (0,(b x i j).val.1)) := by
    simpa only [B,hu.2.1] using hB.self_of_nhds.continuousAt.tendsto
  have hv : Tendsto u (𝓝 x) (𝓝 0) := hu.2.1 ▸ hu.1.continuousAt.tendsto
  filter_upwards [hB,ht.eventually (ha _),(hv.eventually hA).eventually_nhds] with z hz hd heq
  refine ⟨fun y => A (B y),hd.comp z hz,?_⟩
  filter_upwards [heq] with y h
  intro p hp
  have hw := h (b y i j).val.1 p
  simp only [hχ _ ((tube_window_bounds he hy _ hp).2.trans (by norm_num)),one_mul] at hw
  exact hw

theorem near_tube_jet_rep (a i j : Index) (ε : ℝ) (Y : XY → XY) :
    ∀ᶠ z in 𝓝 x, TubeRep (by linarith : 3/2 < s) z ε Y (fun y p =>
      partialD a (fun q => physicalBranch hs r (u y) (b y) q i j)
        (movedPoint (canonicalChart hs) (u y) p)) := by
  cases a using Fin.cases with
  | zero =>
    have hz : spacePart (basis 0) = 0 := by ext k; simp [spacePart,basis]
    filter_upwards with z
    refine ⟨fun _ => 0,contDiffAt_const,?_⟩
    filter_upwards with y
    intro p _
    simp [partialD,hz]
  | succ k =>
    let B := fun y => (u y,(b y i j).val.1)
    have hB := near_shell_input hdu hb i j
    have ht : Tendsto B (𝓝 x) (𝓝 (0,(b x i j).val.1)) := by
      simpa only [B,hu.2.1] using hB.self_of_nhds.continuousAt.tendsto
    have hv : Tendsto u (𝓝 x) (𝓝 0) := hu.2.1 ▸ hu.1.continuousAt.tendsto
    filter_upwards [hB,ht.eventually (near_gradientSolve_smooth hs _),
      (hv.eventually (gradientSolve_eq hs)).eventually_nhds] with z hz hd heq
    refine ⟨fun y => gradientSolve hs (B y) k,contDiffAt_pi.mp (hd.comp z hz) k,?_⟩
    filter_upwards [heq] with y h
    intro p _
    exact h (b y i j).val.1 k p

end
variable (hr : 4 ≤ r) (he : ε ∈ Set.Ioc (0:ℝ) (1/24)) (hy : BaselineChart (W x))
    (hu : LocalMotion hs r x u) (hw : TubeLabels hs x u ε W)
    (hdu : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ u z)
    (hb : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ b z)
    (hc : ∀ᶠ y in 𝓝 x, ClassicalSource (branchMetric hs r (u y) (b y)))
include hr he hy hu hw hdu hb hc

theorem near_onRing_full_order (i j : Index) :
    ∀ᶠ w in 𝓝 x, LabelPatch (by linarith : 3/2 < s) r w ε (W x) (fun y z =>
      onRing ε (W y) (physicalBranch hs r (u y) (b y)) z i j) := by
  obtain ⟨R,hd,hk,hR⟩ := tube_frame he hy hw
  filter_upwards [eventually_all.mpr fun l => eventually_all.mpr fun m =>
    near_tube_metric_rep hu hdu hb he hy l m,hR.eventually_nhds,hc.eventually_nhds] with w hv hrw hcw
  have h := tube_rep_sum fun l => tube_rep_sum fun m =>
    ((hv l m).mul_cut (hd j m) (hk j m)).mul_cut (hd i l) (hk i l)
  apply h.label hr he hy
  filter_upwards [hrw,hcw] with y h1 h2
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

theorem near_onRing_jet_full_order (a i j : Index) :
    ∀ᶠ w in 𝓝 x, LabelPatch (by linarith : 3/2 < s) r w ε (W x) (fun y z =>
      partialD a (fun q => physicalBranch hs r (u y) (b y) q i j)
        (atMeridian ε (W y) z)) := by
  obtain ⟨R,hd,hk,hR⟩ := tube_frame he hy hw
  filter_upwards [eventually_all.mpr fun k => eventually_all.mpr fun l =>
    eventually_all.mpr fun m => near_tube_jet_rep hu hdu hb k l m ε (W x),
    hR.eventually_nhds,hc.eventually_nhds] with w hv hrw hcw
  have h := tube_rep_sum fun k => tube_rep_sum fun l => tube_rep_sum fun m =>
    (((hv k l m).mul_cut (hd j m) (hk j m)).mul_cut
      (hd i l) (hk i l)).mul_cut (hd a k) (hk a k)
  apply h.label hr he hy
  filter_upwards [hrw,hcw] with y h1 h2
  intro p hp
  obtain ⟨θ,hp',hθ⟩ := h1 p hp
  have ha : AxialMetric (physicalBranch hs r (u y) (b y)) := h2.2.1.2
  have hval := spin_jet_one ha (fun k l => (h2.2.2 k l).1) θ
    (atMeridian ε (W y) (tubeLabel ε (W x) p)) a i j
  rw [hp'] at hval
  simp only [hθ]
  exact hval


end Dust.Spectral.Spatial
