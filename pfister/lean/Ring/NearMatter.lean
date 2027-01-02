import Ring.NearPhysical
import Ring.NearMotion
import Ring.NearJets
import Ring.NearPatch
import Ring.FreeRhs
import Ring.LabelPatch
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 1200000

open Filter Topology
variable {s : ℝ}

open Dust.Finite Dust.Clock Dust.RelMotion
variable {r ε : ℝ} {hs : 3/2 < s-1} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {u : E → Motion hs} {δ t : E → ℝ} {W : E → XY → XY} {b : E → SourceArray hs r}

variable {a : ℝ} {bb : 1 < a-1} {Q : E → FreeArgs bb}

def NearTubeInputs (hs : 3/2 < s-1) (r : ℝ) (x : E) (u : E → Motion hs) (ε : ℝ)
    (W : E → XY → XY) (bb : 1 < a-1) (Q : E → FreeArgs bb) (b : E → SourceArray hs r) : Prop :=
  ∃ (R J : E → Space → ℝ) (V : E → Space → XY) (H : E → Space → Tensor),
    MatterInputs hs r x R J V H ∧ (∀ᶠ z in 𝓝 x, MatterPatches hs r z R J V H) ∧ ∀ᶠ y in 𝓝 x, ∀ p,
      let a := tubeLabel ε (W x) p
      rad a ≤ 2 → R y p = radiusAt ε (W y) a ∧ J y p = areaAt (W y) a ∧
        V y p = freeVelocity bb (Q y) a ∧
        H y p = onRing ε (W y) (physicalBranch hs r (u y) (b y)) a

private theorem free_weight_bound (q : FreeArgs bb) (l : XY) (hl : 3/2 < rad l) :
    freeWeight bb q l = 0 := by
  by_contra hn
  exact hl.not_ge ((arc_disk (by norm_num : (0:ℝ) ≤ 3/2)).mp
    (weight_support bb (diskArgs bb q.1).2 hn))

private theorem free_tube_weight (hr : 4 ≤ r) (he : ε ∈ Set.Ioc (0:ℝ) (1/24))
    (hy : BaselineChart (W x))
    (hweight : LabelPatch hs r x ε (W x) (fun y => freeWeight bb (Q y))) :
    LocalPatch hs 0 r x (fun y p => freeWeight bb (Q y) (tubeLabel ε (W x) p)) := by
  obtain ⟨A,hA,ha⟩ := hweight
  have hc := tube_profile_patch hs hr he hy x arc_cut_smooth
    (fun _ h => arc_cut_zero (by linarith))
  apply (hc.mul hA).congr
  filter_upwards [ha] with y h
  funext p
  let l := tubeLabel ε (W x) p
  change arcCut l * A y p = freeWeight bb (Q y) l
  rcases le_or_gt (rad l) 2 with hp|hp
  · have e : A y p = freeWeight bb (Q y) l := h p hp
    rcases le_or_gt (rad l) (3/2) with hl|hl
    · simp only [e,arc_cut_one (show rad l ≤ 7/4 by linarith),one_mul]
    · simp only [e,free_weight_bound (Q y) l hl,mul_zero]
  · simp only [arc_cut_zero hp.le,zero_mul,
      free_weight_bound (Q y) l (by linarith)]

theorem near_free_matter (hr : 8 ≤ r) (he : ε ∈ Set.Ioc (0:ℝ) (1/24))
    (hy : BaselineChart (W x)) (hu : LocalMotion hs r x u) (hw : TubeLabels hs x u ε W)
    (hdu : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ u z) (hj : NearJets hs r x u b)
    (hd : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ δ z) (h0 : δ x = 0)
    (hl : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ (fun y => Real.sqrt (t y / ε)) z)
    (hweight : ∀ᶠ z in 𝓝 x, LabelPatch hs r z ε (W x) (fun y => freeWeight bb (Q y)))
    (h : NearTubeInputs hs r x u ε W bb Q b) : ∀ᶠ z in 𝓝 x, FreeCompact hs r z u δ ε t W bb Q b := by
  obtain ⟨R,J,V,H,hM,hN,hA⟩ := h
  have hr' : 1 ≤ r := by linarith
  let P := fun y => movedPoint (canonicalChart hs) (u y)
  let G := fun y => physicalBranch hs r (u y) (b y)
  let v := fun y p => fourVelocity (δ y) (R y p) (Real.sqrt (t y / ε)) (V y p) (H y p)
  have hp := near_patch_physical hr' hd hl h0 hM
    (hweight.mono fun _ hh => free_tube_weight (by linarith) he hy hh) hN ε
  obtain ⟨Z,hZ,hz⟩ := near_moved_coordinates hu hdu hr
  have hi := near_inverse_initial (hN.mono fun _ hh => hh.radius) hr'
    (fun p => (hM.positive p).ne') hM.radiusInv
  have ht : ∀ᶠ y in 𝓝 x, ∀ p, undo (W y) (sectionAt ε (P y p)) = tubeLabel ε (W x) p := by
    filter_upwards [hw] with y hW
    intro p
    unfold P
    rw [hW.2.2 p]
    exact tube_transport_section he hW.1 hW.2.1 (W x) p
  unfold NearJets at hj
  filter_upwards [hp,hZ,hi,hj,hd,ht.eventually_nhds,hA.eventually_nhds,hz.eventually_nhds]
    with z ⟨hv,hρ⟩ hZ hi ⟨hH,_,_⟩ hd ht hA hz
  have hg (i j) : LocalPatch hs 0 r z (fun y p => trialMetric (δ y) (G y) (P y p) i j) := by
    have hc := (localPatch_one hs hr' z).scale (contDiffAt_const (c := RelMotion.flat i j))
    apply (hc.add (((hH i j).forget_weight hr').scale (hd.pow 2))).congr
    filter_upwards with y
    funext p
    simp [trialMetric,RelMotion.perturbed,P,G,physicalBranch]
  have hv' := masked_patch (V:=v) (P:=Z) (C:=fun _ _ => 1) (localPatch_one hs hr' z) hi hv hZ
  intro i j
  let F := fun y p => independentMatter (δ y) ε (t y) (W y)
    (freeVelocity bb (Q y)) (freeWeight bb (Q y)) (G y) (P y p) i j
  have hf : LocalPatch hs 0 r z F := by
    apply (patch_matter (G := fun y p => trialMetric (δ y) (G y) (P y p))
      (V := fun y p => maskedVelocity 1 (R y p) (v y p) (Z y p)) hg hv' hρ i j).congr
    filter_upwards [ht,hA,hz] with y hty hY hZ'
    funext p
    simp only [F,independentMatter,hty p,Matrix.of_apply]
    by_cases hp : rad (tubeLabel ε (W x) p) ≤ 2
    · obtain ⟨hR,hJ,hV,hG⟩ := hY p hp
      have hP : Z y p = P y p := hZ' p (tube_label_bound he hy hp)
      simp only [v,hR,hJ,hV,hG,hP,G]
    · have hw' := free_weight_bound (Q y) (tubeLabel ε (W x) p) (by linarith)
      simp [hw',scaledDensity,matterRhs]
  have ho : ∀ᶠ y in 𝓝 z, ∀ p, r ≤ radial p → F y p = 0 := by
    filter_upwards [ht] with y ht'
    intro p hp
    have hl' : 3/2 < rad (tubeLabel ε (W x) p) := by
      by_contra! hle
      have hle' := tube_label_bound he hy (p:=p) (by linarith)
      linarith
    have hw' := free_weight_bound (Q y) (tubeLabel ε (W x) p) hl'
    rw [← ht' p] at hw'
    unfold F
    rw [independent_zero _ _ _ _ _ _ _ _ hw']
    rfl
  obtain ⟨A,ha,hA'⟩ := patch_compact_core hf hr' ho
  exact ⟨A,ha,hA'.and ho⟩


end Dust.Spectral.Spatial
