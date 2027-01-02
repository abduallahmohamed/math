import Ring.TurnDisk
import Ring.ArcEval
import Ring.DiskMultiplier
noncomputable section
open Dust.Finite Dust.Clock MeasureTheory Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 1250000
variable {s ε : ℝ} {Y : XY → XY}

variable {E : Type}
  {x : E} {h : 1 < s} {V : E → DiskVector h}

def turnChart (h : 1 < s) (Y : XY → XY) (x : E) (V : E → DiskVector h)
    (y : E) (p : XY) : XY :=
  Y p + diskCutoff p • vectorValue h (V y - V x) p

theorem turn_origin (Y : XY → XY) (x : E) (V : E → DiskVector h) :
    turnChart h Y x V x = Y := by
  funext p
  simp [turnChart,vectorValue,diskValue]

theorem turn_outer (Y : XY → XY) (x : E) (V : E → DiskVector h) (hy : BaselineChart Y)
    (y : E) (p : XY) (hp : 3 < rad p) : turnChart h Y x V y p = 0 := by
  have ha : 9 ≤ p.1^2 + p.2^2 := by
    by_contra! hq
    exact hp.not_ge (Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩)
  simp [turnChart,diskCutoff_zero ha,hy.outside p hp]

theorem turn_agree (ha : EqOn Y (vectorValue h (V x)) (closedRegion 2)) (y : E) :
    EqOn (turnChart h Y x V y) (vectorValue h (V y)) (closedRegion 2) := by
  intro p hp
  have hc : diskCutoff p = 1 := diskCutoff_one (by
    change p.1^2+p.2^2 ≤ (2:ℝ)^2 at hp
    linarith)
  rw [turnChart,hc,one_smul,ha hp]
  ext <;> simp [vectorValue,diskValue]

theorem turn_c1 (hs : 1 < s-2) (hy : BaselineChart Y) (x : E)
    (V : E → DiskVector h) (y : E) :
    ContDiff ℝ 1 (deform (turnChart h Y x V y)) := by
  have hv : ContDiff ℝ 1 (vectorValue h (V y - V x)) :=
    (arc_eval h hs).comp (f := fun p : XY => (V y - V x,p)) (contDiff_const.prodMk contDiff_id)
  exact contDiff_id.add ((hy.smooth.of_le (by simp)).add
    ((diskCutoff_smooth.of_le (by simp)).smul hv))

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem turn_components (hv : ContDiffAt ℝ ∞ V x)
    (ha : EqOn Y (vectorValue h (V x)) (closedRegion 2)) :
    DiskFamily h x (fun y p => (deform (turnChart h Y x V y) p).1) ∧
    DiskFamily h x (fun y p => (deform (turnChart h Y x V y) p).2) := by
  obtain ⟨a,ha'⟩ := smooth_disk h (contDiff_fst (E := ℝ) (F := ℝ))
  obtain ⟨b,hb'⟩ := smooth_disk h (contDiff_snd (E := ℝ) (F := ℝ))
  refine ⟨⟨fun y => a + (V y).1,contDiffAt_const.add hv.fst,?_⟩,
    ⟨fun y => b + (V y).2,contDiffAt_const.add hv.snd,?_⟩⟩
  · filter_upwards with y
    intro p hp
    rw [deform,turn_agree ha y hp,Prod.fst_add,← ha' p hp]
    simp [diskValue,vectorValue]
  filter_upwards with y
  intro p hp
  rw [deform,turn_agree ha y hp,Prod.snd_add,← hb' p hp]
  simp [diskValue,vectorValue]

end Dust.Spectral.Spatial
