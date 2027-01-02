import Ring.JetBalance
import Ring.SpeedArc
noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set
namespace Dust.Spectral
variable {a b : ℝ} {m : ℕ}
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

lemma combine_lifts {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F)
    {A S G D T : F} (hc : S - G - A ∈ range L) (hs : S - D ∈ range L)
    (hg : G - T ∈ range L) : A - D + T ∈ range L := by
  obtain ⟨c,hc⟩ := hc
  obtain ⟨s,hs⟩ := hs
  obtain ⟨g,hg⟩ := hg
  refine ⟨s - g - c,?_⟩
  rw [map_sub,map_sub,hc,hs,hg]
  abel

theorem jet_output (bb : 1 < b-1) (hb' : 3 < b) (hm : b ≤ 2*m) (e : ThinIndex)
    (U : XY → XY) (hf : PlanePair (show 1 < b+2 by linarith) (arcSecond U)) :
    let hb : 1 < b := by linarith
    let ha : 1 < b+1 := by linarith
    let h : b ≤ b+1 := by linarith
    let G := physicalGravity bb hm e
    ∀ (z w : motionGraph hb × ℝ) (Y : XY → DiskInput bb) (S : XY → DiskVector hb),
    LapState hb 1 U w →
    Y 0 = referenceInput bb + changeShape bb (positionPart hb z) →
    DifferentiableAt ℝ G (Y 0) →
    ‖diskMul hb (radiusShift hb (e.val,z))‖ < 1 →
    ContDiffAt ℝ 2 S 0 → ContDiffAt ℝ 2 (G ∘ Y) 0 →
    (∀ x, rad x < 2 → ∀ᶠ v in 𝓝 (0:XY),
      vectorValue hb (diskResult hb (G (Y v))) x = vectorValue hb (S v) x -
        speedSq (x+v) • (arcSecond U (x+v) - (x+v))) →
    jetLap S - fderiv ℝ (cubicSpin hb) (e.val,z) (0,w) ∈ range (lowerVector ha hb h) →
    jetLap (G ∘ Y) - fderiv ℝ G (Y 0) (changeShape bb (positionPart hb w)) ∈
      range (lowerField ha hb h) →
    diskResult hb (fderiv ℝ (thinResidual bb hm e) z w).1 ∈ range (lowerVector ha hb h) := by
  intro hb ha h G z w Y S hw h0 hd hr hs hg he hS hG
  obtain ⟨V,hV⟩ := speed_arc hb' hf
  have hc := clock_remainder h bb hw hs hg he V hV
  rw [h0] at hd hG
  rw [residual_shape bb hm e z w hd hr]
  exact combine_lifts (lowerVector ha hb h) ⟨V,hc.symm⟩ hS hG
end Dust.Spectral
