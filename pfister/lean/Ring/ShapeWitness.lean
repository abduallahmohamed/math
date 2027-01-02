import Ring.ShapeRemainder
noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral
variable {a b : ℝ} {n m : ℕ}
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

theorem shape_witness (ba : 1 < a-1) (bb : 1 < b-1) (h : b ≤ a)
    (hn : a ≤ 2*n) (hm : b ≤ 2*m) (e : ThinIndex) (U : XY → XY) :
    let ha : 1 < a := by linarith
    let hb : 1 < b := by linarith
    let G := physicalGravity bb hm e
    ∀ z w, ShiftJet ba hn e 1 U z → ShiftJet bb hm e 2 U w →
    CompatibleGravity ba bb h hn hm e (referenceInput ba + changeShape ba (positionPart ha z)) →
    ∃ Y : XY → DiskInput bb, ContDiff ℝ 2 Y ∧
    diskArgs bb (Y 0) = (positionPart hb w,diskDensity bb) ∧
    ContDiffAt ℝ 2 (G ∘ Y) 0 ∧
    (∀ v : XY, rad v ≤ 1/2 → ∀ x ∈ closedRegion 2,
      deform (vectorValue hb (diskArgs bb (Y v)).1) x = deform U (x+v)) ∧
    (∀ᶠ v in 𝓝 (0 : XY),
      (∀ x ∈ closedRegion 2, x+v ∈ closedRegion 2 →
        deform (vectorValue hb (diskArgs bb (Y v)).1) x = deform (vectorValue hb (positionPart hb w)) (x+v)) ∧
      (∀ x, weightValue bb (diskArgs bb (Y v)).2 x = density (x+v)) ∧
      ShiftBalance bb e.val w.2 (vectorValue hb (positionPart hb w)) v (Y v) ∧
      DiskForceEq hb (diskResult hb (G (Y v))) (vectorValue hb (diskArgs bb (Y v)).1)
        (weightValue bb (diskArgs bb (Y v)).2) (radialPart e.val 1 0) (radialPart e.val 0 1)) ∧
    jetLap (G ∘ Y) - fderiv ℝ G (Y 0) (changeShape bb (diskArgs bb (jetLap Y)).1) ∈ range (lowerField ha hb h) := by
  intro ha hb G z w hz hw hc
  obtain ⟨X,hX,h0,_,hv,hd⟩ := hz
  obtain ⟨Y,hY,hy,hg,hu,ht⟩ := hw
  refine ⟨Y,hY,hy,hg,hu,ht,?_⟩
  have hp := lower_shift_path ba bb h U X Y hv hu (hd.mono fun _ q => q.2.1)
    (ht.mono fun _ q => q.2.1)
  have he : X 0 = referenceInput ba + changeShape ba (positionPart ha z) := by
    change diskArgs ba (X 0) = diskArgs ba (referenceInput ba + changeShape ba (positionPart ha z))
    rw [h0]
    exact Prod.ext (zero_add _).symm (add_zero _).symm
  rw [← he] at hc
  exact shape_remainder hX.contDiffAt hY.contDiffAt hc hp (ht.mono fun _ q => q.2.1)
end Dust.Spectral
