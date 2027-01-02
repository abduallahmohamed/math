import Ring.OrbitKick
import Ring.StateFamily
noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 4096
variable {s ε : ℝ} {Y : XY → XY}
    {k : 1 < s} {z : StateAt k} {hs : 3/2 < s-1}
    {v : ℝ × StateAt k → Motion hs} {φ : ℝ × StateAt k → SourceArray hs 8}

private theorem kick_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {c : E → ℝ} (b : 3/2 < s) (hc : ContDiffAt ℝ ∞ c x) :
    LabelPatch b 8 x ε Y (fun y _ => c y) := by
  refine ⟨_,(localPatch_one b (by norm_num : (1:ℝ) ≤ 8) x).scale hc,?_⟩
  filter_upwards with y
  intro p _
  simp

theorem SolvedTube.kick_family
    (h : SolvedTube hs 8 ε ((0:ℝ),z) (stateChart k Y z) Prod.fst (fun y => y.2.2) v φ)
    (he : ε ∈ Ioc (0:ℝ) (1/24)) (hy : BaselineChart Y)
    (hp : 0 < z.2) (ha : 1 < s-2) (hn : ∃ n : ℕ, s = n)
    (heq : EqOn Y (vectorValue k (positionPart k z)) (closedRegion 2)) :
    let K := fun q : (ℝ × StateAt k) × XY =>
      kickForce q.1.1 ε q.1.2.2 (stateChart k Y z q.1) (physicalBranch hs 8 (v q.1) (φ q.1)) q.2
    DiskFamily k (((0:ℝ),z),(0:XY)) (fun q p => (K q p).1) ∧
    DiskFamily k (((0:ℝ),z),(0:XY)) (fun q p => (K q p).2) := by
  intro K
  let x := (((0:ℝ),z),(0:XY))
  let W := fun q : (ℝ × StateAt k) × XY => stateChart k Y z q.1
  let U := fun q : (ℝ × StateAt k) × XY => physicalBranch hs 8 (v q.1) (φ q.1)
  let δ := fun q : (ℝ × StateAt k) × XY => q.1.1
  let R := fun q => radiusAt ε (W q)
  let V := fun q p => sectionVelocity (W q) p + q.2
  let H := fun q => onRing ε (W q) (U q)
  have hr : (4:ℝ) ≤ 8 := by norm_num
  have b : 3/2 < s := by linarith
  have hY : BaselineChart (W x) := h.baseline
  have lift {f : ℝ × StateAt k → XY → ℝ} (hf : DiskFamily k ((0:ℝ),z) f) :
      LabelPatch b 8 x ε (W x) (fun q => f q.1) := by
    obtain ⟨A,hA,hv⟩ := hf
    have ht : Tendsto Prod.fst (𝓝 x) (𝓝 ((0:ℝ),z)) := continuousAt_fst
    have hf' : DiskFamily k x (fun q => f q.1) :=
      ⟨A ∘ Prod.fst,hA.comp x contDiffAt_fst,ht.eventually hv⟩
    exact hf'.patch b hr hn he hY
  have hd : ContDiffAt ℝ ∞ δ x := contDiffAt_fst.fst
  have hl : ContDiffAt ℝ ∞ (fun q : (ℝ × StateAt k) × XY => q.1.2.2) x :=
    contDiffAt_fst.snd.snd
  have hL := (hl.div_const ε).sqrt (div_pos hp he.1).ne'
  have hv : ContDiffAt ℝ ∞ (fun y : ℝ × StateAt k => positionPart k y.2) (0,z) :=
    (positionPart k).contDiff.contDiffAt.comp _ contDiffAt_snd
  have hc (c : ℝ) := label_fixed b hr he hY x (contDiff_const (c := c))
  have hR : LabelPatch b 8 x ε (W x) R :=
    (hc 1).add ((hc ε).mul (lift (turn_components hv heq).1))
  have hC : ContDiff ℝ ∞ (R x) := by
    have hX : ContDiff ℝ ∞ (deform (W x)) := contDiff_id.add hY.smooth
    exact contDiff_const.add (contDiff_const.mul hX.fst)
  have hw := state_velocity ha hy heq
  have h1 : LabelPatch b 8 x ε (W x) (fun q p => (V q p).1) :=
    (lift hw.1).add (kick_const b (x := x) contDiffAt_snd.fst)
  have h2 : LabelPatch b 8 x ε (W x) (fun q p => (V q p).2) :=
    (lift hw.2).add (kick_const b (x := x) contDiffAt_snd.snd)
  obtain ⟨hb,hI⟩ := label_clock_rate (V := V) (H := H) hr he hY hd hL rfl hR hC
    (fun _ h => meridian_positive hY he h) h1 h2 (fun i j => lift (h.value i j))
  obtain ⟨f,g⟩ := label_force (U := U) (I := fun q p => (RelMotion.perturbed (δ q) (H q p))⁻¹)
    (P := fun q => atMeridian ε (W q)) (V := V) hr hd hR hb h1 h2 hI
    (fun a i j => lift (h.jet a i j))
  exact ⟨f.disk (by norm_num) hn he hY,g.disk (by norm_num) hn he hY⟩

end Dust.Spectral.Spatial
