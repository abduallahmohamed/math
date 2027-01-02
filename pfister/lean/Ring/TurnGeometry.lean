import Ring.TurnChart
import Ring.DiskFamilyDeriv
import Ring.LabelGeometry
noncomputable section
open Dust.Finite Dust.Clock MeasureTheory Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 430000
variable {s ε : ℝ} {Y : XY → XY}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {h : 1 < s} {V : E → DiskVector h}

theorem turn_geometry {r : ℝ} (hr : 4 ≤ r) (hs : 3/2 < s-1) (hs' : 1 < s-2)
    (hn : ∃ n : ℕ, s = n) (he : ε ∈ Ioc (0:ℝ) (1/24)) (hy : BaselineChart Y)
    (hv : ContDiffAt ℝ ∞ V x) (ha : EqOn Y (vectorValue h (V x)) (closedRegion 2)) :
    LabelGeometry hs r x ε (turnChart h Y x V) := by
  have hn' : ∃ n : ℕ, s-1 = n := by
    obtain ⟨n,rfl⟩ := hn
    cases n with
    | zero => norm_num at hs
    | succ n => exact ⟨n,by push_cast; ring⟩
  let W := turnChart h Y x V
  have hb : BaselineChart (W x) := by rw [show W x = Y from turn_origin Y x V]; exact hy
  obtain ⟨hf,hg⟩ := turn_components hv ha
  have hd (y : E) : ContDiff ℝ 1 (deform (W y)) := turn_c1 hs' hy x V y
  have hf' (i : Fin 2) : LabelPatch hs r x ε (W x)
      (fun y p => (fderiv ℝ (deform (W y)) p (Finite.xy (Spectral.axes i))).1) := by
    have e (y : E) : labelDir (Finite.xy (Spectral.axes i)) (fun p => (deform (W y) p).1) =
        fun p => (fderiv ℝ (deform (W y)) p (Finite.xy (Spectral.axes i))).1 := by
      funext p
      unfold labelDir
      rw [((hd y).differentiable one_ne_zero p).hasFDerivAt.fst.fderiv]
      rfl
    apply (congrArg (LabelPatch hs r x ε (W x)) (funext e)).mp
    exact (hf.deriv hs (Eventually.of_forall fun y => (hd y).fst) i).patch hs hr hn' he hb
  have hg' (i : Fin 2) : LabelPatch hs r x ε (W x)
      (fun y p => (fderiv ℝ (deform (W y)) p (Finite.xy (Spectral.axes i))).2) := by
    have e (y : E) : labelDir (Finite.xy (Spectral.axes i)) (fun p => (deform (W y) p).2) =
        fun p => (fderiv ℝ (deform (W y)) p (Finite.xy (Spectral.axes i))).2 := by
      funext p
      unfold labelDir
      rw [((hd y).differentiable one_ne_zero p).hasFDerivAt.snd.fderiv]
      rfl
    apply (congrArg (LabelPatch hs r x ε (W x)) (funext e)).mp
    exact (hg.deriv hs (Eventually.of_forall fun y => (hd y).snd) i).patch hs hr hn' he hb
  apply label_geometry hr he hb ((hf.lower hs).patch hs hr hn' he hb)
  · simpa only [xy_axes.1] using hf' 0
  · simpa only [xy_axes.2] using hf' 1
  · simpa only [xy_axes.1] using hg' 0
  · simpa only [xy_axes.2] using hg' 1

end Dust.Spectral.Spatial
