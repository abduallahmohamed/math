import Ring.StateFamily
import Ring.MatterTube
noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 80000
set_option synthInstance.maxSize 4096
variable {s ε : ℝ} {Y : XY → XY}
    {k : 1 < s} {z : StateAt k} {hs : 3/2 < s-1}
    {v : ℝ × StateAt k → Motion hs} {φ : ℝ × StateAt k → SourceArray hs 8}

private abbrev ClockArgs := ℝ × ℝ × XY × (Index → Index → ℝ)

private theorem clock_open_at (a : ClockArgs) (h0 : a.1 = 0) (hr : 0 < a.2.1) :
    ∀ᶠ b in 𝓝 a, RelMotion.ClockRegion b.1 b.2.1 b.2.2.1 (Matrix.of b.2.2.2) ∧
      (RelMotion.perturbed b.1 (Matrix.of b.2.2.2)).det ≠ 0 := by
  have hh (i j : Index) : ContDiffAt ℝ ∞ (fun b : ClockArgs => Matrix.of b.2.2.2 i j) a := by
    change ContDiffAt ℝ ∞ (fun b : ClockArgs => b.2.2.2 i j) a
    fun_prop
  have h := RelMotion.matter_region_near (H := fun b : ClockArgs => Matrix.of b.2.2.2)
    (ε := 1) (J := fun _ => 1) zero_lt_one contDiffAt_fst contDiffAt_snd.fst
    contDiffAt_const contDiffAt_snd.snd.fst hh h0 hr zero_lt_one
  exact h.mono fun _ hb => ⟨hb.1,hb.2.1.ne⟩

private abbrev DiskPoint := ↥(closedRegion 2)

private theorem clock_disk_cont {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {f : E → XY → ℝ} (hf : DiskFamily k x f) (p : DiskPoint) :
    ContinuousAt (fun q : E × DiskPoint => f q.1 q.2.val) (x,p) := by
  obtain ⟨A,ha,he⟩ := hf
  have hc : ContinuousAt (fun q : E × DiskPoint => diskValue k (A q.1) q.2.val) (x,p) :=
    ((continuous_realAt k).comp (Finite.xy.symm.continuous.comp
      (continuous_subtypeVal.comp continuous_snd))).continuousAt.clm_apply
      ((extendH k).continuous.continuousAt.comp (ha.continuousAt.comp continuousAt_fst))
  apply hc.congr
  filter_upwards [continuousAt_fst.eventually he] with q hq
  exact hq q.2.val q.2.property

private theorem clock_compact {E : Type} [NormedAddCommGroup E]
    {x : E} {F : E × DiskPoint → ClockArgs} (hc : ∀ p, ContinuousAt F (x,p))
    (h0 : ∀ p, (F (x,p)).1 = 0) (hr : ∀ p, 0 < (F (x,p)).2.1) :
    ∀ᶠ y in 𝓝 x, ∀ p : DiskPoint,
      RelMotion.ClockRegion (F (y,p)).1 (F (y,p)).2.1 (F (y,p)).2.2.1 (Matrix.of (F (y,p)).2.2.2) ∧
        (RelMotion.perturbed (F (y,p)).1 (Matrix.of (F (y,p)).2.2.2)).det ≠ 0 := by
  let S := {q | RelMotion.ClockRegion (F q).1 (F q).2.1 (F q).2.2.1 (Matrix.of (F q).2.2.2) ∧
    (RelMotion.perturbed (F q).1 (Matrix.of (F q).2.2.2)).det ≠ 0}
  have hu : ({x} : Set E) ×ˢ (univ : Set DiskPoint) ⊆ interior S := by
    rintro ⟨y,p⟩ ⟨hy',_⟩
    obtain rfl : y = x := hy'
    exact mem_interior_iff_mem_nhds.mpr ((hc p).eventually (clock_open_at _ (h0 p) (hr p)))
  let _ : CompactSpace DiskPoint := isCompact_iff_compactSpace.mp (compact_closedRegion 2)
  obtain ⟨U,V,hU,_,hx,hV,hS⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_univ isOpen_interior hu
  filter_upwards [hU.mem_nhds (hx (mem_singleton x))] with y hy'
  intro p
  exact interior_subset (hS ⟨hy',hV (mem_univ p)⟩)

theorem SolvedTube.collar_clock
    (h : SolvedTube hs 8 ε ((0:ℝ),z) (stateChart k Y z) Prod.fst (fun y => y.2.2) v φ)
    (he : ε ∈ Ioc (0:ℝ) (1/24)) (hy : BaselineChart Y)
    (_hp : 0 < z.2) (ha : 1 < s-2) (_hn : ∃ n : ℕ, s = n)
    (heq : EqOn Y (vectorValue k (positionPart k z)) (closedRegion 2)) :
    ∀ᶠ y in 𝓝 ((0:ℝ),z), ∀ p ∈ closedRegion 2,
      let W := stateChart k Y z y
      let U := physicalBranch hs 8 (v y) (φ y)
      let x := atMeridian ε W p
      RelMotion.ClockRegion y.1 (radiusAt ε W p) (sectionVelocity W p) (U x) ∧
        (trialMetric y.1 U x).det ≠ 0 := by
  let x := ((0:ℝ),z)
  let F : (ℝ × StateAt k) × DiskPoint → ClockArgs := fun q =>
    let W := stateChart k Y z q.1
    let U := physicalBranch hs 8 (v q.1) (φ q.1)
    (q.1.1,radiusAt ε W q.2.val,sectionVelocity W q.2.val,
      fun i j => onRing ε W U q.2.val i j)
  have hv : ContDiffAt ℝ ∞ (fun y : ℝ × StateAt k => positionPart k y.2) (0,z) :=
    (positionPart k).contDiff.contDiffAt.comp _ contDiffAt_snd
  have hw := state_velocity ha hy heq
  have hc (p : DiskPoint) : ContinuousAt F (x,p) :=
    continuousAt_fst.fst.prodMk ((continuousAt_const.add (continuousAt_const.mul
      (clock_disk_cont (turn_components hv heq).1 p))).prodMk
      (((clock_disk_cont hw.1 p).prodMk (clock_disk_cont hw.2 p)).prodMk
        (continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => clock_disk_cont (h.value i j) p)))
  have hr (p : DiskPoint) : 0 < (F (x,p)).2.1 :=
    meridian_positive h.baseline he (a := p.val)
      (le_trans (Real.sqrt_le_iff.mpr ⟨by norm_num,p.property⟩ : rad p.val ≤ 2) (by norm_num))
  filter_upwards [clock_compact hc (fun _ => rfl) hr] with y hy'
  intro p hmem
  exact hy' ⟨p,hmem⟩

end Dust.Spectral.Spatial
