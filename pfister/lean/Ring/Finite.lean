import Ring.Force
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.LinearCombination
open MeasureTheory Real Set Metric Filter
open scoped Topology
noncomputable section
namespace Dust.Finite

/-! S is the source radius, S+εx the target radius, and z the scaled
height difference. The normalized azimuth parameter is t = φ/π on 0..1.
The angular kernel includes the draft's mass normalization π. -/

def chord (t : ℝ) := sin (π / 2 * t) ^ 2
def sep (ε S x z t : ℝ) := ε^2 * (x^2 + z^2) + 4 * S * (S + ε*x) * chord t
def integrand (ε S x z t : ℝ) := -π / √(sep ε S x z t)
def potential (ε S x z : ℝ) := ∫ t in Ioc (0 : ℝ) 1, integrand ε S x z t

def component (ε S a b x z t : ℝ) :=
  π * ε * (a * (ε*x + 2*S*chord t) + b * (ε*z)) / (sep ε S x z t * √(sep ε S x z t))
def force (ε S a b x z : ℝ) := ∫ t in Ioc (0 : ℝ) 1, component ε S a b x z t

lemma projection (ε S x z a b t : ℝ) (hu : a^2 + b^2 ≤ 1) :
    |a * (ε*x + 2*S*chord t) + b * (ε*z)| ≤ √(sep ε S x z t) := by
  have hc : 0 ≤ chord t := sq_nonneg _
  have hl : chord t ≤ 1 := Real.sin_sq_le_one _
  let A := ε*x + 2*S*chord t
  let B := ε*z
  have e : A^2 + B^2 ≤ sep ε S x z t := by
    have : 0 ≤ 4 * S^2 * chord t * (1 - chord t) := by
      have : 0 ≤ 1 - chord t := sub_nonneg.mpr hl
      positivity
    unfold sep
    dsimp [A,B]
    linarith only [this]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  apply le_trans _ e
  change (a*A + b*B)^2 ≤ A^2 + B^2
  linarith only [mul_le_mul_of_nonneg_right hu (add_nonneg (sq_nonneg A) (sq_nonneg B)),
    sq_nonneg (a*B-b*A)]

lemma pointwise {ε S x z a b t : ℝ} (hε : 0 < ε) (hu : a^2 + b^2 ≤ 1)
    (hs : 0 < sep ε S x z t) :
    ‖component ε S a b x z t‖ ≤ π * ε / sep ε S x z t := by
  have hp := Real.sqrt_pos.mpr hs
  rw [component, Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hs hp), abs_mul,
    abs_of_pos (mul_pos pi_pos hε)]
  calc
    _ ≤ π * ε * √(sep ε S x z t) / (sep ε S x z t * √(sep ε S x z t)) := by
      gcongr
      exact projection _ _ _ _ _ _ _ hu
    _ = _ := by field_simp

lemma primitive {A B : ℝ} (ha : 0 < A) (hb : 0 < B) :
    (∫ t in Ioc (0 : ℝ) 1, 2 * B / (A+t)^2) ≤ 2 * B / A := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun x => -2*B/(A+x)) (2*B/(A+t)^2) t := by
    rw [uIcc_of_le zero_le_one]
    intro t ht
    have h := add_pos_of_pos_of_nonneg ha ht.1
    convert (hasDerivAt_const t (-2 * B)).div ((hasDerivAt_id' t).const_add A) h.ne' using 1
    ring
  have hi : IntervalIntegrable (fun t => 2*B/(A+t)^2) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2)
      (fun _ ht => pow_ne_zero 2 (add_pos_of_pos_of_nonneg ha ht.1).ne')
  rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  rw [add_zero, neg_mul, neg_div, neg_div]
  linarith only [show 0 < 2 * B / (A + 1) by positivity]

theorem force_bound {ε S x z a b : ℝ} (hε : 0 < ε)
    (hr : 1 / 2 ≤ S) (hr' : 1 / 2 ≤ S + ε*x) (hu : a^2 + b^2 ≤ 1)
    (hd : 0 < x^2 + z^2) : ‖force ε S a b x z‖ ≤ 2 * π / √(x^2 + z^2) := by
  let A := ε * √(x^2 + z^2)
  have ha : 0 < A := by unfold A; positivity
  have hlo : ∀ t ∈ Ioc (0 : ℝ) 1, (A+t)^2 ≤ 2 * sep ε S x z t := by
    intro t ht
    have e : A^2 = ε^2 * (x^2 + z^2) := by
      rw [show A = _ from rfl, mul_pow, Real.sq_sqrt hd.le]
    have e₁ : 1 ≤ 4 * S * (S + ε*x) := by
      linarith only [mul_le_mul hr hr' (by norm_num) (by linarith)]
    have e₂ : t^2 ≤ chord t := pow_le_pow_left₀ ht.1.le (le_sin_mul ht.1.le ht.2) 2
    unfold sep
    unfold chord at e₂ ⊢
    linarith only [e, sq_nonneg (A-t), e₂, mul_le_mul_of_nonneg_right e₁ (sq_nonneg
      (sin (π / 2 * t)))]
  have hi : IntegrableOn (fun t => 2*(π*ε)/(A+t)^2) (Ioc (0 : ℝ) 1) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
    exact continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2)
      (fun _ ht => pow_ne_zero 2 (add_pos_of_pos_of_nonneg ha ht.1).ne')
  apply (norm_integral_le_integral_norm _).trans
  refine (integral_mono_of_nonneg (ae_of_all _ (fun _ => norm_nonneg _)) hi ?_).trans ?_
  swap
  · refine (primitive ha (mul_pos pi_pos hε)).trans ?_
    dsimp [A]
    apply le_of_eq
    field_simp
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hp := pow_pos (add_pos ha ht.1) 2
    have hs : 0 < sep ε S x z t := by linarith only [hp, hlo t ht]
    apply (pointwise hε hu hs).trans
    rw [div_le_div_iff₀ hs hp]
    linarith only [mul_le_mul_of_nonneg_left (hlo t ht) (mul_pos pi_pos hε).le]

lemma derivative {ε S x z a b t v : ℝ} (h : 0 < sep ε S (x+v*a) (z+v*b) t) :
    HasDerivAt (fun u => integrand ε S (x+u*a) (z+u*b) t)
      (component ε S a b (x+v*a) (z+v*b) t) v := by
  have d : HasDerivAt (fun u => sep ε S (x+u*a) (z+u*b) t)
      (2 * ε * (a * (ε*(x+v*a) + 2*S*chord t) + b * (ε*(z+v*b)))) v := by
    have dx := ((hasDerivAt_id' v).mul_const a).const_add x
    have dz := ((hasDerivAt_id' v).mul_const b).const_add z
    convert ((((dx.pow 2).add (dz.pow 2)).const_mul (ε^2)).add
      ((((dx.const_mul ε).const_add S).const_mul (4*S)).mul_const (chord t))) using 1
    · rfl
    ring
  have hp := Real.sqrt_pos.mpr h
  convert (hasDerivAt_const v (-π)).div (d.sqrt h.ne') hp.ne' using 1
  · rfl
  unfold component
  rw [Real.sq_sqrt h.le]
  field_simp
  ring

theorem potential_deriv {ε S x z a b : ℝ} (hε : 0 < ε)
    (hr : 1 / 2 ≤ S) (hr' : 1 / 2 ≤ S + ε*x) (hu : a^2 + b^2 ≤ 1)
    (hd : 0 < x^2 + z^2) :
    HasDerivAt (fun v => potential ε S (x+v*a) (z+v*b)) (force ε S a b x z) 0 := by
  let A := ε^2 * (x^2 + z^2) / 2
  have ha : 0 < A := by unfold A; positivity
  let s := {v : ℝ | A < ε^2 * ((x+v*a)^2 + (z+v*b)^2) ∧ 0 < S + ε*(x+v*a)}
  have hs : s ∈ 𝓝 0 := by
    have hh : Continuous (fun v : ℝ => ε^2 * ((x+v*a)^2 + (z+v*b)^2)) := by fun_prop
    have hh' : Continuous (fun v : ℝ => S + ε*(x+v*a)) := by fun_prop
    have op : IsOpen s := (isOpen_lt (continuous_const (y := A)) hh).inter (isOpen_lt (continuous_const (y := (0:ℝ))) hh')
    apply op.mem_nhds
    simp [s, A]
    unfold A at ha
    constructor <;> linarith
  have hlo (t v : ℝ) (hv : v ∈ s) : A < sep ε S (x+v*a) (z+v*b) t := by
    have hp := hv.2
    have hS : 0 < S := by linarith
    exact hv.1.trans_le (le_add_of_nonneg_right (by unfold chord; positivity))
  let F := fun v t : ℝ => integrand ε S (x+v*a) (z+v*b) t
  let G := fun v t : ℝ => component ε S a b (x+v*a) (z+v*b) t
  have hf (v : ℝ) (hv : v ∈ s) : Continuous (F v) := by
    apply continuous_const.div
    · unfold sep chord; fun_prop
    · intro t; exact (Real.sqrt_pos.mpr (ha.trans (hlo t v hv))).ne'
  have hg : Measurable (G 0) := by
    unfold G component sep chord
    fun_prop
  have res := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioc (0 : ℝ) 1)) (F := F) (F' := G)
    (bound := fun _ => π * ε / A) hs
    (by filter_upwards [hs] with v hv; exact (hf v hv).aestronglyMeasurable)
    ((hf 0 (mem_of_mem_nhds hs)).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    hg.aestronglyMeasurable
    (ae_of_all _ fun t v hv => (pointwise hε hu (ha.trans (hlo t v hv))).trans
      (div_le_div_of_nonneg_left (mul_pos pi_pos hε).le ha (hlo t v hv).le))
    (integrableOn_const measure_Ioc_lt_top.ne)
    (ae_of_all _ fun t v hv => derivative (ha.trans (hlo t v hv)))
  simpa only [F, G, zero_mul, add_zero, potential, force] using res.2

end Dust.Finite
#print axioms Dust.Finite.force_bound
#print axioms Dust.Finite.potential_deriv

namespace Dust.Finite
open Dust.Force

def kernel (ε a b : ℝ) (X : Plane → Plane) (w : Plane → ℝ) (p q : Plane) :=
  w q * force ε (1 + ε * X q 0) a b ((X p - X q) 0) ((X p - X q) 1)

variable {ε a b R m W : ℝ} {X : Plane → Plane} {w : Plane → ℝ}

lemma measurable_kernel (hx : Measurable X) (hw : Measurable w) :
    StronglyMeasurable (Function.uncurry (kernel ε a b X w)) := by
  let K := fun p : Plane × Plane => component ε (1 + ε * X p.2 0) a b
    ((X p.1 - X p.2) 0) ((X p.1 - X p.2) 1)
  have hm : Measurable (Function.uncurry K) := by
    have h (i : Fin 2) : Measurable (fun p => X p i) :=
      (PiLp.continuous_apply 2 _ i).measurable.comp hx
    change Measurable (fun p : (Plane × Plane) × ℝ => K p.1 p.2)
    simp only [K, PiLp.sub_apply, component, sep, chord]
    fun_prop
  exact (hw.comp measurable_snd).stronglyMeasurable.mul
    (hm.stronglyMeasurable.integral_prod_right (ν := volume.restrict (Ioc (0 : ℝ) 1)))

theorem field_bound (hx : Measurable X) (hw : Measurable w) (hε : 0 < ε)
    (hu : a^2 + b^2 ≤ 1) (hm : 0 < m) (hW : 0 ≤ W)
    (hwb : ∀ q ∈ ball 0 R, ‖w q‖ ≤ W)
    (hr : ∀ p ∈ ball 0 R, 1/2 ≤ 1 + ε * X p 0)
    (hs : ∀ p ∈ ball 0 R, ∀ q ∈ ball 0 R, m * ‖p-q‖ ≤ ‖X p - X q‖) :
    (∀ p ∈ ball 0 R, IntegrableOn (kernel ε a b X w p) (ball 0 R) ∧
      ‖∫ q in ball (0 : Plane) R, kernel ε a b X w p q‖ ≤
        (W * (2*π) / m) * budget R) ∧
    MemLp (fun p => ∫ q in ball (0 : Plane) R, kernel ε a b X w p q) 2
      (volume.restrict (ball (0 : Plane) R)) := by
  have bound : ∀ p ∈ ball 0 R, ∀ q ∈ ball 0 R, q ≠ p →
      ‖kernel ε a b X w p q‖ ≤ (W * (2*π) / m) * envelope (p-q) := by
    intro p hp q hq hne
    have hpq := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
    have he := hs p hp q hq
    have hd := (mul_pos hm hpq).trans_le he
    have e : ‖X p - X q‖^2 = ((X p - X q) 0)^2 + ((X p - X q) 1)^2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hr' : 1/2 ≤ 1 + ε * X q 0 + ε * (X p - X q) 0 := by
      rw [PiLp.sub_apply]
      linarith only [hr p hp]
    have hh := force_bound (z := (X p - X q) 1) hε (hr q hq) hr' hu (e ▸ sq_pos_of_pos hd)
    rw [← e, Real.sqrt_sq hd.le] at hh
    rw [kernel, norm_mul]
    calc
      _ ≤ W * (2*π / ‖X p - X q‖) := mul_le_mul (hwb q hq) hh (norm_nonneg _) hW
      _ ≤ W * (2*π / (m * ‖p-q‖)) := by gcongr
      _ = (W * (2*π) / m) * ‖p-q‖⁻¹ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
  exact ⟨fun _ hp => dominated_force (measurable_kernel hx hw) (by positivity) bound hp,
    dominated_force_L2 (measurable_kernel hx hw) (by positivity) bound⟩
end Dust.Finite

#print axioms Dust.Finite.field_bound
