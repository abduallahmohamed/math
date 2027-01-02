import Ring.SmoothProbe
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.SpecialFunctions.PolarCoord

noncomputable section
open MeasureTheory Set Filter Topology
namespace Dust.Finite

def testPair (F G : Scalar) (y : ℝ × ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :=
  F (p.1-y.1) (p.2-y.2) * fderiv ℝ f p (1,0) +
  G (p.1-y.1) (p.2-y.2) * fderiv ℝ f p (0,1)

/-- Translation of a probe centered at the source. The source itself is
null, and the probe's derivative vanishes outside the closed disk. -/
theorem translate_probe {F G : Scalar} {L : ℝ} {y : ℝ × ℝ} {f : ℝ × ℝ → ℝ}
    (hz : ∀ p : ℝ × ℝ, L^2 ≤ (p.1-y.1)^2 + (p.2-y.2)^2 → f p = 0) :
    let g := fun p => f (p+y)
    let D := fun p : ℝ × ℝ => F p.1 p.2 * fderiv ℝ g p (1,0) +
      G p.1 p.2 * fderiv ℝ g p (0,1)
    (IntegrableOn D (puncture L) → Integrable (testPair F G y f)) ∧
    (∫ p, testPair F G y f p) = (∫ p in puncture L, D p) ∧
    (∫ p, ‖testPair F G y f p‖) = ∫ p in puncture L, ‖D p‖ := by
  intro g D
  have trans (p : ℝ × ℝ) : testPair F G y f (p+y) = D p := by
    simp only [D,g,fderiv_comp_add_right,testPair,Prod.fst_add,Prod.snd_add,add_sub_cancel_right]
  have off : ∀ᵐ p ∂volume, p ∉ puncture L → D p = 0 := by
    filter_upwards [Measure.ae_ne volume (0 : ℝ × ℝ)] with p hp
    intro hout
    have hpos : 0 < p.1 ^ 2 + p.2 ^ 2 := by
      by_contra! h
      have h₁ : p.1 = 0 := by nlinarith [sq_nonneg p.2]
      have h₂ : p.2 = 0 := by nlinarith [sq_nonneg p.1]
      exact hp (Prod.ext h₁ h₂)
    have hgt : L^2 < p.1 ^ 2 + p.2 ^ 2 := lt_of_not_ge fun h => hout ⟨hpos,h⟩
    have hcont : Continuous (fun q : ℝ × ℝ => q.1^2 + q.2^2) := by fun_prop
    have hzero : g =ᶠ[𝓝 p] (fun _ => (0 : ℝ)) := by
      filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds hgt)] with q hq
      apply hz
      simp only [Prod.fst_add,Prod.snd_add,add_sub_cancel_right]
      exact le_of_lt hq
    simp [D,hzero.fderiv_eq (𝕜 := ℝ)]
  refine ⟨?_,?_,?_⟩
  · intro hint
    have hm : MeasurableSet (puncture L) := by
      unfold puncture
      have h : Measurable (fun p : ℝ × ℝ => p.1^2+p.2^2) := by fun_prop
      exact (measurableSet_lt (measurable_const (a := (0:ℝ))) h).inter (measurableSet_le h (measurable_const (a := L^2)))
    have hi : Integrable D := by
      apply ((integrable_indicator_iff hm).mpr hint).congr
      filter_upwards [off] with p hp
      by_cases h : p ∈ puncture L
      · exact indicator_of_mem h D
      · rw [indicator_of_notMem h, hp h]
    have he : testPair F G y f = D ∘ (fun p => p + -y) := by
      funext p
      simpa using trans (p + -y)
    rw [he]
    exact (measurePreserving_add_right volume (-y)).integrable_comp_of_integrable hi
  · rw [setIntegral_eq_integral_of_ae_compl_eq_zero off,
      ← integral_add_right_eq_self (testPair F G y f) y]
    exact integral_congr_ae (Eventually.of_forall trans)
  · have hoff : ∀ᵐ p ∂volume, p ∉ puncture L → ‖D p‖ = 0 :=
      off.mono fun _ h hp => norm_eq_zero.mpr (h hp)
    rw [setIntegral_eq_integral_of_ae_compl_eq_zero hoff,
      ← integral_add_right_eq_self (fun p => ‖testPair F G y f p‖) y]
    exact integral_congr_ae (Eventually.of_forall (fun p => congrArg norm (trans p)))

end Dust.Finite
#print axioms Dust.Finite.translate_probe
