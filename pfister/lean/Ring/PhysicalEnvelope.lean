import Ring.Density
import Ring.CartesianIntegral
import Mathlib.MeasureTheory.Group.Integral

noncomputable section
open MeasureTheory Real Set Filter Topology
namespace Dust.Finite

def closedRegion (R : ℝ) := {p : XY | p.1^2+p.2^2 ≤ R^2}

def invRadius (y p : XY) := 1 / √((p.1-y.1)^2+(p.2-y.2)^2)

lemma measurableSet_closedRegion (R : ℝ) : MeasurableSet (closedRegion R) :=
  measurableSet_le (show Measurable (fun p : XY => p.1^2+p.2^2) by fun_prop)
    (measurable_const (a := R^2))

private def radialInv (x z : ℝ) := 1 / √(x^2+z^2)

private lemma radial_mass {L : ℝ} (hL : 0 < L) :
    IntegrableOn (Function.uncurry radialInv) (puncture L) ∧
    (∫ p in puncture L, Function.uncurry radialInv p) = L*(2*π) := by
  have hc : ContinuousOn (Function.uncurry radialInv) (puncture L) := by
    intro p hp
    exact (continuousWithinAt_const.div
      (show ContinuousWithinAt (fun q : XY => √(q.1^2 + q.2^2)) (puncture L) p by fun_prop)
      (Real.sqrt_pos_of_pos hp.1).ne')
  have he (r : ℝ) (hr : r ∈ Ioc 0 L) (t : ℝ) : bulk radialInv r t = 1 := by
    unfold bulk polarVal radialInv
    rw [mul_pow,mul_pow,← mul_add,cos_sq_add_sin_sq, mul_one,sqrt_sq hr.1.le]
    field_simp [hr.1.ne']
  have hb (r : ℝ) (hr : r ∈ Ioc 0 L) (t : ℝ) : ‖bulk radialInv r t‖ ≤ 1 := by
    rw [he r hr t,norm_one]
  refine ⟨cartesian_integrable hL zero_le_one hc hb, ?_⟩
  rw [cartesian_integral hL zero_le_one hc hb]
  calc
    _ = ∫ _r in Ioc 0 L, 2*π := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      simp only [he r hr, setIntegral_const, volume_real_Ioc, sub_zero,
        max_eq_left (by positivity : 0 ≤ 2*π), smul_eq_mul, mul_one]
    _ = _ := by rw [setIntegral_const, volume_real_Ioc, sub_zero, max_eq_left hL.le, smul_eq_mul]

/-- A single budget for all source locations, including points on the rim.
The shifted disk is contained in the disk of twice the radius up to the pole. -/
theorem invRadius_L1 {R : ℝ} {y : XY} (hR : 0 < R) (hy : y ∈ closedRegion R) :
    IntegrableOn (invRadius y) (closedRegion R) ∧
    (∫ p in closedRegion R, invRadius y p) ≤ 2*R*(2*π) := by
  have he : MeasurableEmbedding (fun p : XY => p + -y) :=
    (Homeomorph.addRight (-y)).measurableEmbedding
  have hp := measurePreserving_add_right volume (-y)
  obtain ⟨hi,hm⟩ := radial_mass (by positivity : 0 < 2*R)
  have hs : closedRegion R ≤ᵐ[volume] (fun p => p + -y) ⁻¹' puncture (2*R) := by
    filter_upwards [Measure.ae_ne volume y] with p hne
    intro h
    change p.1^2+p.2^2 ≤ R^2 at h
    change y.1^2+y.2^2 ≤ R^2 at hy
    change (p + -y) ∈ puncture (2*R)
    simp only [puncture,mem_ofPred_eq,Prod.fst_sub,Prod.snd_sub,
      ← sub_eq_add_neg]
    constructor
    · by_contra! hh
      have hx : p.1 = y.1 := by nlinarith [sq_nonneg (p.2-y.2)]
      have hz : p.2 = y.2 := by nlinarith [sq_nonneg (p.1-y.1)]
      exact hne (Prod.ext hx hz)
    · nlinarith [sq_nonneg (p.1+y.1),sq_nonneg (p.2+y.2)]
  have heq : invRadius y = Function.uncurry radialInv ∘ (fun p => p + -y) := by
    ext p
    simp [invRadius,Function.uncurry,radialInv,sub_eq_add_neg]
  rw [heq]
  have hi' := (hp.integrableOn_comp_preimage he).mpr hi
  refine ⟨hi'.mono_set_ae hs,?_⟩
  rw [← hm, ← hp.setIntegral_preimage_emb he (Function.uncurry radialInv)]
  refine setIntegral_mono_set hi' (Eventually.of_forall fun p => ?_) hs
  simp only [Function.comp_apply,Function.uncurry,radialInv]
  positivity

lemma norm_invRadius (y p : XY) : ‖invRadius y p‖ = invRadius y p := by
  rw [Real.norm_eq_abs, abs_of_nonneg]
  unfold invRadius
  positivity

theorem invRadius_norm_bound {R : ℝ} {y : XY} (hR : 0 < R) (hy : y ∈ closedRegion R) :
    (∫ p in closedRegion R, ‖invRadius y p‖) ≤ 2*R*(2*π) := by
  simp only [norm_invRadius]
  exact (invRadius_L1 hR hy).2

end Dust.Finite
#print axioms Dust.Finite.invRadius_L1
#print axioms Dust.Finite.invRadius_norm_bound
