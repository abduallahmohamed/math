import Ring.JetSpatial
noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set
namespace Dust.Spectral
variable {b : ℝ}
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

def vectorAtPoint (h : 1 < b) (x : XY) : DiskVector h →L[ℝ] XY :=
  let ev := (realAt h (Finite.xy.symm x)).comp (extendH h)
  ev.prodMap ev

def shapeAtPoint (bb : 1 < b-1) (x : XY) : DiskInput bb →L[ℝ] XY :=
  let h : 1 < b := by linarith
  (vectorAtPoint h x).comp (ContinuousLinearMap.fst ℝ (DiskVector h) (WeightH bb))

def fieldAtPoint (h : 1 < b) (x : XY) : DiskOutput h →L[ℝ] XY := vectorAtPoint h x

lemma placement_lap {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : XY → E} (hy : ContDiffAt ℝ 2 Y 0) (P : E →L[ℝ] XY) (U : XY → XY) (x : XY)
    (he : ∀ᶠ v in 𝓝 (0:XY), x + P (Y v) = x+v+U (x+v)) :
    P (jetLap Y) = labelPair 1 U x := by
  let I := ContinuousLinearMap.id ℝ XY
  have hc := P.contDiff.contDiffAt.comp 0 hy
  have hh : ContDiffAt ℝ 2 (fun v => (P ∘ Y) v - I v) 0 :=
    hc.sub I.contDiff.contDiffAt
  have ht := jetLap_at hh I U x (he.mono fun v hv => by
    change P (Y v) - v = U (x+v)
    rw [add_assoc] at hv
    rw [add_left_cancel hv]
    abel)
  rw [jetLap_sub_linear hc I,jetLap_linear P hy] at ht
  exact ht

theorem shape_lap (bb : 1 < b-1) {Y : XY → DiskInput bb} (hy : ContDiffAt ℝ 2 Y 0)
    (U : XY → XY) :
    let h : 1 < b := by linarith
    (∀ v : XY, rad v ≤ 1/2 → ∀ x ∈ closedRegion 2,
      deform (vectorValue h (diskArgs bb (Y v)).1) x = deform U (x+v)) →
    ∀ w, LapState h 1 U w → (diskArgs bb (jetLap Y)).1 = positionPart h w := by
  intro h hv w hw
  apply vectorValue_ext
  intro x hx
  exact (placement_lap hy (shapeAtPoint bb x) U x
    ((rad_cont.continuousAt.eventually (gt_mem_nhds (show rad (0:XY) < 1/2 by norm_num [rad]))).mono
      fun v hh => hv v (le_of_lt hh) x hx)).trans (hw.2.1 hx)
end Dust.Spectral
