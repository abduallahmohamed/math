import Ring.WeakIntegral
import Ring.ClockSpin

noncomputable section
open Dust.Finite Dust.Spectral MeasureTheory Set
namespace Dust.Clock

private lemma identity_chart : LocalChart 0 0 (closedRegion (3/2)) where
  smooth := contDiff_const
  small := zero_lt_one
  bound := by intro p; simp
  displacement := by intro p _; simp
  inside := by
    intro p hp
    change p.1^2+p.2^2 ≤ (3/2:ℝ)^2 at hp
    linarith

/-- The supported clock density gives an absolutely integrable flat force
at every label, even when the target belongs to the source disk. -/
theorem flat_sample (p : XY) (hp : p ∈ closedRegion 2) (a b : ℝ) :
    let f := fun q : XY => density q * flatPart a b q (p.1-q.1) (p.2-q.2)
    Integrable f ∧ signedField 0 (closedRegion (3/2)) density (flatPart a b) p = ∫ q, f q := by
  intro f
  have hs := measurableSet_closedRegion (3/2)
  have hd := density_smooth.continuous
  obtain ⟨M,hM⟩ := (compact_closedRegion (3/2)).exists_bound_of_continuousOn hd.continuousOn
  have hp' : p ∈ closedRegion 3 := by
    change p.1^2+p.2^2 ≤ (2:ℝ)^2 at hp
    change p.1^2+p.2^2 ≤ (3:ℝ)^2
    linarith
  have component {U : XY → Scalar} (h : SampleBound 0 (closedRegion (3/2)) U 1) :
      IntegrableOn (fun q : XY => density q * U q (p.1-q.1) (p.2-q.2)) (closedRegion (3/2)) := by
    simpa only [sample,deform,Pi.zero_apply,add_zero] using
      (sample_integral identity_chart hs hd.measurable (le_max_right M 0)
        (fun q hq => (hM q hq).trans (le_max_left _ _)) h p hp').1
  have hi : IntegrableOn f (closedRegion (3/2)) := by
    have hx := (component identity_chart.log_sample.1).const_mul a
    have hz := (component identity_chart.log_sample.2).const_mul b
    refine (hx.add hz).congr (ae_of_all _ fun q => ?_)
    simp only [f,flatPart,flatX,flatZ,Pi.add_apply,add_div,mul_div_assoc]
    ring
  have hsup : Function.support f ⊆ closedRegion (3/2) := by
    intro q hq
    apply density_support
    intro h
    exact hq (by simp [f,h])
  refine ⟨(integrableOn_iff_integrable_of_support_subset hsup).mp hi,?_⟩
  have he : (fun q => density q * sample (deform 0) (flatPart a b) q p) = f := by
    simp [f,sample,deform]
  rw [signedField_integral hs hd.measurable _ _ (he.symm ▸ hi),he,
    ← integral_indicator hs,indicator_eq_self.mpr hsup]

end Dust.Clock
#print axioms Dust.Clock.flat_sample
