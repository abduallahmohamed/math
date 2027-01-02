import Ring.StateFamily
import Ring.MatterTube
noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {s ε : ℝ} {Y : XY → XY}
    {k : 1 < s} {z : StateAt k} {hs : 3/2 < s-1}
    {v : ℝ × StateAt k → Motion hs} {φ : ℝ × StateAt k → SourceArray hs 8}

private abbrev MatterArgs := ℝ × ℝ × XY × (Index → Index → ℝ) × ℝ

private def Good (ε : ℝ) (b : MatterArgs) : Prop :=
  RelMotion.MatterRegion b.1 b.2.1 ε b.2.2.2.2 b.2.2.1 (Matrix.of b.2.2.2.1)

private theorem matter_open_at (he : 0 < ε) (a : MatterArgs) (h0 : a.1 = 0)
    (hr : 0 < a.2.1) (hj : 0 < a.2.2.2.2) :
    ∀ᶠ b in 𝓝 a, Good ε b := by
  have hh (i j : Index) : ContDiffAt ℝ ∞ (fun b : MatterArgs => Matrix.of b.2.2.2.1 i j) a := by
    change ContDiffAt ℝ ∞ (fun b : MatterArgs => b.2.2.2.1 i j) a
    fun_prop
  exact RelMotion.matter_region_near (H := fun b : MatterArgs => Matrix.of b.2.2.2.1)
    (J := fun b => b.2.2.2.2) he contDiffAt_fst contDiffAt_snd.fst
    contDiffAt_snd.snd.snd.snd contDiffAt_snd.snd.fst hh h0 hr hj

private abbrev MatterPoint := ↥(closedRegion 2)

private theorem matter_disk_cont {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {f : E → XY → ℝ} (hf : DiskFamily k x f) (p : MatterPoint) :
    ContinuousAt (fun q : E × MatterPoint => f q.1 q.2.val) (x,p) := by
  obtain ⟨A,ha,he⟩ := hf
  have hc : ContinuousAt (fun q : E × MatterPoint => diskValue k (A q.1) q.2.val) (x,p) :=
    ((continuous_realAt k).comp (Finite.xy.symm.continuous.comp
      (continuous_subtypeVal.comp continuous_snd))).continuousAt.clm_apply
      ((extendH k).continuous.continuousAt.comp (ha.continuousAt.comp continuousAt_fst))
  apply hc.congr
  filter_upwards [continuousAt_fst.eventually he] with q hq
  exact hq q.2.val q.2.property

private theorem matter_compact {E : Type} [NormedAddCommGroup E]
    {x : E} {F : E × MatterPoint → MatterArgs} (hc : ∀ p, ContinuousAt F (x,p))
    (h0 : ∀ p, (F (x,p)).1 = 0) (hr : ∀ p, 0 < (F (x,p)).2.1)
    (hj : ∀ p, 0 < (F (x,p)).2.2.2.2) (he : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∀ p : MatterPoint, Good ε (F (y,p)) := by
  let S := {q | Good ε (F q)}
  have hu : ({x} : Set E) ×ˢ (univ : Set MatterPoint) ⊆ interior S := by
    rintro ⟨y,p⟩ ⟨hy',_⟩
    obtain rfl : y = x := hy'
    exact mem_interior_iff_mem_nhds.mpr ((hc p).eventually (matter_open_at he _ (h0 p) (hr p) (hj p)))
  let _ : CompactSpace MatterPoint := isCompact_iff_compactSpace.mp (compact_closedRegion 2)
  obtain ⟨U,V,hU,_,hx,hV,hS⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_univ isOpen_interior hu
  filter_upwards [hU.mem_nhds (hx (mem_singleton x))] with y hy'
  intro p
  exact interior_subset (hS ⟨hy',hV (mem_univ p)⟩)

private theorem area_cont (ha : 1 < s-2) (hy : BaselineChart Y) (z : StateAt k) :
    Continuous (fun q : (ℝ × StateAt k) × XY => areaAt (stateChart k Y z q.1) q.2) := by
  have hc : ContDiff ℝ 1 (Function.uncurry (fun q : (ℝ × StateAt k) × XY =>
      deform (stateChart k Y z q.1))) := by
    have hv := (arc_eval k ha).comp
      (f := fun q : ((ℝ × StateAt k) × XY) × XY =>
        (positionPart k q.1.1.2 - positionPart k z,q.2)) (by fun_prop)
    exact contDiff_snd.add (((hy.smooth.of_le (by simp)).comp contDiff_snd).add
      (((diskCutoff_smooth.of_le (by simp)).comp contDiff_snd).smul hv))
  have hd : ContDiff ℝ 0 (fun q : (ℝ × StateAt k) × XY =>
      fderiv ℝ (deform (stateChart k Y z q.1)) q.2) :=
    hc.fderiv contDiff_snd (by norm_num)
  simp only [areaAt,det_xy]
  have hl (w : XY) := hd.continuous.clm_apply (continuous_const (y := w))
  exact ((hl _).fst.mul (hl _).snd).sub ((hl _).fst.mul (hl _).snd)

theorem SolvedTube.matter_positive
    (h : SolvedTube hs 8 ε ((0:ℝ),z) (stateChart k Y z) Prod.fst (fun y => y.2.2) v φ)
    (he : ε ∈ Ioc (0:ℝ) (1/24)) (hy : BaselineChart Y)
    (_hp : 0 < z.2) (ha : 1 < s-2) (_hn : ∃ n : ℕ, s = n)
    (heq : EqOn Y (vectorValue k (positionPart k z)) (closedRegion 2)) :
    ∀ᶠ y in 𝓝 ((0:ℝ),z),
      let W := stateChart k Y z y
      let U := physicalBranch hs 8 (v y) (φ y)
      AxialMetric U ∧ ∀ a, rad a ≤ 1 →
        RelMotion.MatterRegion y.1 (radiusAt ε W a) ε (areaAt W a)
          (sectionVelocity W a) (onRing ε W U a) := by
  let x := ((0:ℝ),z)
  let F : (ℝ × StateAt k) × MatterPoint → MatterArgs := fun q =>
    let W := stateChart k Y z q.1
    let U := physicalBranch hs 8 (v q.1) (φ q.1)
    (q.1.1,radiusAt ε W q.2.val,sectionVelocity W q.2.val,
      (fun i j => onRing ε W U q.2.val i j),areaAt W q.2.val)
  have hv : ContDiffAt ℝ ∞ (fun y : ℝ × StateAt k => positionPart k y.2) (0,z) :=
    (positionPart k).contDiff.contDiffAt.comp _ contDiffAt_snd
  have hw := state_velocity ha hy heq
  have hc (p : MatterPoint) : ContinuousAt F (x,p) :=
    continuousAt_fst.fst.prodMk ((continuousAt_const.add (continuousAt_const.mul
      (matter_disk_cont (turn_components hv heq).1 p))).prodMk
      (((matter_disk_cont hw.1 p).prodMk (matter_disk_cont hw.2 p)).prodMk
        ((continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => matter_disk_cont (h.value i j) p).prodMk
          ((area_cont ha hy z).comp
            (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))).continuousAt)))
  have hr (p : MatterPoint) : 0 < (F (x,p)).2.1 :=
    meridian_positive h.baseline he (a := p.val)
      (le_trans (Real.sqrt_le_iff.mpr ⟨by norm_num,p.property⟩ : rad p.val ≤ 2) (by norm_num))
  have hj (p : MatterPoint) : 0 < (F (x,p)).2.2.2.2 := h.baseline.small.positive p.val
  filter_upwards [matter_compact hc (fun _ => rfl) hr hj he.1,h.classical] with y hy' hcl
  refine ⟨hcl.2.1.2,?_⟩
  intro a hmem
  exact hy' ⟨a,(Real.sqrt_le_iff.mp (show rad a ≤ 2 by linarith)).2⟩

end Dust.Spectral.Spatial
#print axioms Dust.Spectral.Spatial.SolvedTube.matter_positive
