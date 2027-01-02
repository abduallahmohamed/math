import Ring.JetPlacement
import Ring.ForcePath
import Ring.ResidualShape
noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set
namespace Dust.Spectral
variable {b a : ℝ}
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

lemma jetLap_difference {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {X : XY → E} {Y : XY → F}
    (hx : ContDiffAt ℝ 2 X 0) (hy : ContDiffAt ℝ 2 Y 0)
    (P : E →L[ℝ] XY) (Q : F →L[ℝ] XY) (T : XY → XY) (x : XY)
    (he : ∀ᶠ v in 𝓝 (0:XY), Q (Y v) = P (X v) - T (x+v)) :
    P (jetLap X) - Q (jetLap Y) = labelPair 1 T x := by
  let L := ContinuousLinearMap.fst ℝ E F
  let R := ContinuousLinearMap.snd ℝ E F
  have hc := hx.prodMk hy
  have ht := jetLap_at hc (P.comp L - Q.comp R) T x (he.mono fun v hv => by
    change P (X v) - Q (Y v) = _
    rw [hv,sub_sub_cancel])
  change P (L _) - Q (R _) = _ at ht
  rw [← jetLap_linear L hc,← jetLap_linear R hc] at ht
  exact ht

theorem clock_remainder {ha : 1 < a} {hb : 1 < b} (h : b ≤ a) (bb : 1 < b-1)
    {U : XY → XY} {w : motionGraph hb × ℝ} (hw : LapState hb 1 U w)
    {S : XY → DiskVector hb} {G : XY → DiskOutput hb}
    (hs : ContDiffAt ℝ 2 S 0) (hg : ContDiffAt ℝ 2 G 0)
    (he : ∀ x, rad x < 2 → ∀ᶠ v in 𝓝 (0:XY),
      vectorValue hb (diskResult hb (G v)) x = vectorValue hb (S v) x -
        speedSq (x+v) • (arcSecond U (x+v) - (x+v)))
    (V : DiskVector ha)
    (hv : EqOn (fun p => labelPair 1 (fun q => speedSq q • (arcSecond U q - q)) p -
      speedSq p • labelPair 1 (arcSecond U) p) (vectorValue ha V) (closedRegion 2)) :
    jetLap S - diskResult hb (jetLap G) - clockTimes hb w.1.val.2 = lowerVector ha hb h V := by
  have hc (v : DiskVector hb) : Continuous (vectorValue hb v) :=
    (shape_c1 (lift_shape bb (v,diskDensity bb))).continuous
  apply vectorValue_ext
  apply closed_disk_eq (hc _) (hc _)
  intro x hx
  have hd := (arc_disk (x:=x) (r:=2) (by norm_num)).mpr hx.le
  have ht := jetLap_difference hs hg (vectorAtPoint hb x) (fieldAtPoint hb x)
    (fun q => speedSq q • (arcSecond U q - q)) x (he x hx)
  rw [lowerVector_value ha hb h _ hd,← hv hd]
  change vectorAtPoint hb x (_ - _ - _) = _
  rw [map_sub,map_sub]
  change vectorAtPoint hb x (jetLap S) - fieldAtPoint hb x (jetLap G) -
    vectorValue hb (clockTimes hb w.1.val.2) x = _
  rw [ht,clockTimes_apply hb _ hd,← hw.2.2 hd]
end Dust.Spectral
