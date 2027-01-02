import Ring.ComplexSample
import Ring.AxisDerivative

noncomputable section
open Dust.Finite MeasureTheory Set
namespace Dust.Clock
variable {u : XY → XY}

def Separated (u : XY → XY) : Prop :=
  ∀ x y, ‖asC (x-y)‖ ≤ 2 * ‖asC (deform u x) - asC (deform u y)‖

lemma asC_ne {x : XY} (hx : x ≠ 0) : asC x ≠ 0 := by
  intro h
  exact hx (Prod.ext (congrArg Complex.re h) (congrArg Complex.im h))

lemma shift_support (u : XY → XY) {x : XY} (hx : x ∈ closedRegion 2) :
    Function.support (fun z => logSample u x (x-z)) ⊆ closedRegion 4 := by
  intro z hz
  have ht := density_support (show x-z ∈ Function.support density by
    intro he
    exact hz (by simp [logSample,he]))
  change x.1^2+x.2^2 ≤ (2:ℝ)^2 at hx
  change (x.1-z.1)^2+(x.2-z.2)^2 ≤ (3/2:ℝ)^2 at ht
  change z.1^2+z.2^2 ≤ (4:ℝ)^2
  nlinarith [sq_nonneg (2*x.1-z.1),sq_nonneg (2*x.2-z.2)]

theorem shift_sample (hu : Continuous u) (hl : Separated u) :
    (∀ x ∈ closedRegion 2, Integrable (logSample u x)) ∧
    ContinuousOn (fun x => ∫ y, logSample u x y) (closedRegion 2) := by
  let F := fun x z => logSample u x (x-z)
  have ha := asC_continuous
  have hd := density_smooth.continuous
  have hm (x : XY) : Measurable (logSample u x) := by
    unfold logSample deform
    fun_prop
  have hm' (x : XY) : Measurable (F x) := (hm x).comp (measurable_const.sub measurable_id)
  obtain ⟨M,hM⟩ := (compact_closedRegion (3/2)).exists_bound_of_continuousOn hd.continuousOn
  have hM' (y : XY) : ‖density y‖ ≤ max M 0 := by
    by_cases hy : y ∈ Function.support density
    · exact (hM y (density_support hy)).trans (le_max_left _ _)
    rw [Function.notMem_support.mp hy,norm_zero]
    exact le_max_right _ _
  have hb (x z : XY) : ‖F x z‖ ≤ (2*max M 0) * invRadius 0 z := by
    have he := hl x (x-z)
    rw [sub_sub_cancel] at he
    have hi : invRadius 0 z = 1/‖asC z‖ := by simp [invRadius,asC_norm,rad]
    rw [hi]
    unfold F logSample
    rw [norm_mul,Complex.norm_real,norm_inv]
    by_cases hz : z = 0
    · simp [hz,asC]; positivity
    have hp := norm_pos_iff.mpr (asC_ne hz)
    have hq : 0 < ‖asC (deform u x) - asC (deform u (x-z))‖ := by linarith
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right (hM' (x-z)) hp.le,
      mul_le_mul_of_nonneg_left he (le_max_right M 0)]
  have hi := ((invRadius_L1 (by norm_num : (0:ℝ) < 4)
    (show (0:XY) ∈ closedRegion 4 by change (0:ℝ)^2+0^2 ≤ 4^2; norm_num)).1.const_mul (2*max M 0))
  constructor
  · intro x hx
    apply ((volume.measurePreserving_sub_left x).integrable_comp (hm x).aestronglyMeasurable).mp
    apply (integrableOn_iff_integrable_of_support_subset (shift_support u hx)).mp
    exact hi.mono' (hm' x).aestronglyMeasurable (ae_of_all _ (hb x))
  have he (x : XY) (hx : x ∈ closedRegion 2) :
      (∫ z in closedRegion 4, F x z) = ∫ y, logSample u x y := by
    rw [← integral_indicator (measurableSet_closedRegion 4),indicator_eq_self.mpr (shift_support u hx)]
    exact integral_sub_left_eq_self _ _ x
  refine ContinuousOn.congr (f := fun x => ∫ z in closedRegion 4, F x z) ?_
    (fun x hx => (he x hx).symm)
  refine continuousOn_of_dominated (fun x _ => (hm' x).aestronglyMeasurable)
    (fun x _ => ae_of_all _ (hb x)) hi ?_
  filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume (0:XY))] with z hz
  have hn (x : XY) : asC (deform u x) - asC (deform u (x-z)) ≠ 0 := by
    have he' := hl x (x-z)
    rw [sub_sub_cancel] at he'
    intro hh
    rw [hh,norm_zero,mul_zero] at he'
    exact asC_ne hz (norm_le_zero_iff.mp he')
  apply Continuous.continuousOn
  unfold F logSample
  apply Continuous.mul
  · fun_prop
  apply Continuous.inv₀ _ hn
  unfold deform
  fun_prop

end Dust.Clock
