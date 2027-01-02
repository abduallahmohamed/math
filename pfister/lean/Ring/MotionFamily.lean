import Ring.MirrorProjection
import Ring.StateMotionMirror
import Ring.FullVelocity
noncomputable section
open Dust.Finite Dust.Clock MeasureTheory Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 430000
variable {s ε : ℝ} {Y : XY → XY}

set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
variable {k : 1 < s} {z : StateAt k} {hs : 3/2 < s-1}
    {v : ℝ × StateAt k → Motion hs} {φ : ℝ × StateAt k → SourceArray hs 8}

def MotionFamily (k : 1 < s) (ε : ℝ) (Y : XY → XY) (z : StateAt k)
    (B : ℝ × StateAt k → Metric) : Prop :=
  DiskFamily k ((0:ℝ),z) (fun y p => (stateMotion k ε Y z B y p).1) ∧
  DiskFamily k ((0:ℝ),z) (fun y p => (stateMotion k ε Y z B y p).2)

def RepresentsMotion (k : 1 < s) (ε : ℝ) (Y : XY → XY) (z : StateAt k)
    (B : ℝ × StateAt k → Metric) (y : ℝ × StateAt k) (w : mirrorDisk k × ℝ) : Prop :=
  EqOn (vectorValue k w.1.val) (stateMotion k ε Y z B y) (closedRegion 2) ∧
    w.2 = centerMap k (positionPart k y.2)

theorem SolvedTube.motion_family
    (h : SolvedTube hs 8 ε ((0:ℝ),z) (stateChart k Y z) Prod.fst (fun y => y.2.2) v φ)
    (he : ε ∈ Ioc (0:ℝ) (1/24)) (hy : BaselineChart Y) (hm : ChartMirror Y)
    (hp : 0 < z.2) (ha : 1 < s-2) (hn : ∃ n : ℕ, s = n)
    (heq : EqOn Y (vectorValue k (positionPart k z)) (closedRegion 2))
    (hf : MotionFamily k ε Y z (fun q => branchMetric hs 8 (v q) (φ q))) :
    ∃ M : ℝ × StateAt k → mirrorDisk k × ℝ, ContDiffAt ℝ ∞ M (0,z) ∧
      ∀ᶠ y in 𝓝 ((0:ℝ),z), RepresentsMotion k ε Y z
        (fun q => branchMetric hs 8 (v q) (φ q)) y (M y) := by
  obtain ⟨⟨A,hA,eA⟩,⟨B,hB,eB⟩⟩ := hf
  let L := (centerMap k).comp (positionPart k)
  refine ⟨fun y => (projectDisk k (A y,B y),L y.2),
    ((projectDisk k).contDiff.contDiffAt.comp _ (hA.prodMk hB)).prodMk
      (L.contDiff.contDiffAt.comp _ contDiffAt_snd),?_⟩
  filter_upwards [eA,eB,h.motion_mirror he hy hm hp ha hn heq] with y h1 h2 h3
  have hv : EqOn (vectorValue k (A y,B y))
      (stateMotion k ε Y z (fun q => branchMetric hs 8 (v q) (φ q)) y) (closedRegion 2) :=
    fun p hmem => Prod.ext (h1 p hmem) (h2 p hmem)
  refine ⟨?_,rfl⟩
  dsimp only
  rw [projectDisk_eq (mirror_disk_value h3 hv)]
  exact hv

theorem RepresentsMotion.unique {B : ℝ × StateAt k → Metric} {y : ℝ × StateAt k}
    {a b : mirrorDisk k × ℝ} (ha : RepresentsMotion k ε Y z B y a)
    (hb : RepresentsMotion k ε Y z B y b) : a = b :=
  Prod.ext (Subtype.ext (vectorValue_ext (ha.1.trans hb.1.symm))) (ha.2.trans hb.2.symm)

theorem RepresentsMotion.zero {B : ℝ × StateAt k → Metric} {y : ℝ × StateAt k}
    (ha : RepresentsMotion k ε Y z B y 0) :
    MotionLaw y.1 ε y.2.2 (stateChart k Y z y) (poissonMetric (B y)) := by
  intro p hp
  change stateMotion k ε Y z B y p = 0
  rw [← ha.1 (rad_small hp.le)]
  simp [vectorValue,diskValue]

end Dust.Spectral.Spatial
