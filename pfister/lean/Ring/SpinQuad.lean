import Ring.SpinContraction
import Ring.SpinGamma
import Ring.SpinSlope
noncomputable section
namespace Dust.Spectral
set_option maxHeartbeats 750000
variable {θ : ℝ}

theorem spinPair_axial {U : Metric} (h : ∀ θ x, SpinPair θ (U x) (U (spin θ x))) :
    AxialMetric U := by
  apply axial_iff_frame.mpr
  intro t x
  ext a b
  refine Eq.trans ?_ (h t x a b).symm
  simp only [Matrix.mul_apply,Matrix.transpose_apply,spinFrame,Matrix.of_apply,spinSum]
  exact Finset.sum_congr rfl fun i _ => congrArg (_ * ·)
    (Finset.sum_congr rfl fun j _ => mul_comm _ _)

theorem quadRic_axial {U I : Metric} (ha : AxialMetric U)
    (hu : ∀ i j, ContDiff ℝ 2 (fun p => U p i j)) (hi : AxialMetric I) :
    AxialMetric (fun x b c => quadRic U (I x) b c x) := by
  apply spinPair_axial
  intro t x
  have hs : SpinTriple t (fun a b c => invSlope U (I x) a b c x)
      (fun a b c => invSlope U (I (spin t x)) a b c (spin t x)) :=
    invSlope_spin ha hu hi t x
  have hl : SpinTriple t (fun a b c => lowerSlot U a b c x)
      (fun a b c => lowerSlot U a b c (spin t x)) :=
    lowerSlot_spin ha hu t x
  have hg : SpinTriple t (fun a b c => gaugeSlot U a b c x)
      (fun a b c => gaugeSlot U a b c (spin t x)) :=
    gaugeSlot_spin ha hu t x
  have hc : SpinTriple t (fun a b c => slotGamma U (I x) a b c x)
      (fun a b c => slotGamma U (I (spin t x)) a b c (spin t x)) :=
    slotGamma_spin ha hu hi t x
  have h1 := (hs.traceDot hl).sub (hs.first.last.contract hl.last.first).flip
  have h2 := (hs.first.last.contract hg).add (hs.first.last.contract hg.first).flip
  have h3 := (hc.traceDot hc).sub (hc.last.contract hc.last.first).flip
  have h4 := hc.dot (slotGauge_spin ha hu hi t x)
  have H := ((h1.sub h2.half).add h3).add (h4.add h4.flip).half
  simpa only [quadRic,slopePair,gammaProducts,gaugeProducts,Finset.sum_sub_distrib,
    ← Finset.sum_div,Finset.sum_add_distrib] using H

end Dust.Spectral
