import Ring.VariationBound
import Ring.ForceDerivative
import Ring.FieldLimit

noncomputable section
open MeasureTheory Set Real Metric Filter Topology EuclideanGeometry
namespace Dust.Finite
open Dust.Force

def dkernel (ε a b : ℝ) (X V : Plane → Plane) (w : Plane → ℝ) (p q : Plane) :=
  w q * diffForce ε (1+ε*X q 0) a b ((X p-X q) 0) ((X p-X q) 1)
    (V q 0) ((V p-V q) 0) ((V p-V q) 1)

variable {X V : Plane → Plane} {w : Plane → ℝ} {a b ε R m W L : ℝ}

lemma dmeas (hx : Measurable X) (hv : Measurable V) (hw : Measurable w) :
    StronglyMeasurable (Function.uncurry (dkernel ε a b X V w)) := by
  let K := fun p : Plane × Plane => variation ε (1 + ε * X p.2 0) a b
    ((X p.1 - X p.2) 0) ((X p.1 - X p.2) 1) (V p.2 0)
    ((V p.1 - V p.2) 0) ((V p.1 - V p.2) 1)
  have hm : Measurable (Function.uncurry K) := by
    have h (i : Fin 2) : Measurable (fun p => X p i) :=
      (PiLp.continuous_apply 2 _ i).measurable.comp hx
    have k (i : Fin 2) : Measurable (fun p => V p i) :=
      (PiLp.continuous_apply 2 _ i).measurable.comp hv
    change Measurable (fun p : (Plane × Plane) × ℝ => K p.1 p.2)
    simp only [K, PiLp.sub_apply, variation, component, halfSep, sep, chord]
    fun_prop
  exact (hw.comp measurable_snd).stronglyMeasurable.mul
    (hm.stronglyMeasurable.integral_prod_right (ν := volume.restrict (Ioc (0 : ℝ) 1)))

lemma coords (p : Plane) : ‖p‖^2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

lemma dkernel_bound (he : 0 < ε) (he' : ε ≤ 1)
    (hab : a^2+b^2 ≤ 1) (hm : 0 < m) (hL : 0 < L) (hW : 0 ≤ W)
    {p q : Plane} (hne : q ≠ p) (hw : ‖w q‖ ≤ W)
    (hr : 1/2 ≤ 1+ε*X p 0 ∧ 1+ε*X p 0 ≤ 2)
    (hs : 1/2 ≤ 1+ε*X q 0 ∧ 1+ε*X q 0 ≤ 2)
    (hsep : m*‖p-q‖ ≤ ‖X p-X q‖)
    (hv : |V q 0| ≤ L) (hvel : ‖V p-V q‖ ≤ L*‖X p-X q‖) :
    ‖dkernel ε a b X V w p q‖ ≤ W*(92*π*L)/m * envelope (p-q) := by
  have hpq := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have hd := (mul_pos hm hpq).trans_le hsep
  have e : 1+ε*X q 0+ε*(X p-X q) 0 = 1+ε*X p 0 := by rw [PiLp.sub_apply]; ring
  have hc (i : Fin 2) : |(V p-V q) i| ≤ L * √(((X p-X q) 0)^2 + ((X p-X q) 1)^2) := by
    rw [← coords, sqrt_sq hd.le, ← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (V p-V q) i).trans hvel
  have h := diff_bound he he' hs.1 (e.symm ▸ hr.1) hs.2 (e.symm ▸ hr.2) hab
    (by rw [← coords]; positivity) hL hv (hc 0) (hc 1)
  rw [← coords, sqrt_sq hd.le] at h
  rw [dkernel, norm_mul]
  calc
    _ ≤ W * (92*π*L / ‖X p-X q‖) := mul_le_mul hw h (norm_nonneg _) hW
    _ ≤ W * (92*π*L / (m * ‖p-q‖)) := by gcongr
    _ = W*(92*π*L)/m * ‖p-q‖⁻¹ := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)

/-- Only separation at a given parameter is needed for a pair derivative. -/
lemma pair_deriv {y : ℝ} {Y : ℝ → Plane → Plane}
    {p q : Plane} (he : 0 < ε) (hs : 0 < 1+ε*Y y q 0)
    (hr : 0 < 1+ε*Y y p 0) (hd : 0 < ‖Y y p - Y y q‖)
    (dy : ∀ r j i, HasDerivAt (fun τ => Y τ j i) (V j i) r) :
    HasDerivAt (fun r => kernel ε a b (Y r) w p q)
      (dkernel ε a b (Y y) V w p q) y := by
  have e : 1+ε*Y y q 0+ε*(Y y p-Y y q) 0 = 1+ε*Y y p 0 := by rw [PiLp.sub_apply]; ring
  have d := force_path_deriv (ε := ε) (a := a) (b := b) (y := y)
    (S := fun r => 1+ε*Y r q 0) (X := fun r => (Y r p-Y r q) 0)
    (Z := fun r => (Y r p-Y r q) 1) (V := fun _ => V q 0)
    (U := fun _ => (V p-V q) 0) (W := fun _ => (V p-V q) 1)
    (fun r => ((dy r q 0).const_mul ε).const_add 1)
    (fun r => (dy r p 0).sub (dy r q 0)) (fun r => (dy r p 1).sub (dy r q 1))
    continuous_const continuous_const continuous_const hs (e.symm ▸ hr)
    he (by rw [← coords]; positivity)
  exact d.2.const_mul (w q)

theorem field_deriv {Y : ℝ → Plane → Plane} {y : ℝ} {s : Set ℝ}
    (he : 0 < ε) (he' : ε ≤ 1) (hab : a^2+b^2 ≤ 1)
    (hm : 0 < m) (hl : 0 < L) (hW : 0 ≤ W) (hs : s ∈ 𝓝 y)
    (hy : ∀ r ∈ s, Measurable (Y r)) (hv : Measurable V) (hw : Measurable w)
    (hwb : ∀ q ∈ ball 0 R, ‖w q‖ ≤ W)
    (hvb : ∀ q ∈ ball 0 R, |V q 0| ≤ L)
    (hr : ∀ r ∈ s, ∀ p ∈ ball 0 R, 1/2 ≤ 1+ε*Y r p 0 ∧ 1+ε*Y r p 0 ≤ 2)
    (sepY : ∀ r ∈ s, ∀ p ∈ ball 0 R, ∀ q ∈ ball 0 R, m*‖p-q‖ ≤ ‖Y r p-Y r q‖)
    (vel : ∀ r ∈ s, ∀ p ∈ ball 0 R, ∀ q ∈ ball 0 R, ‖V p-V q‖ ≤ L*‖Y r p-Y r q‖)
    (dy : ∀ r j i, HasDerivAt (fun τ => Y τ j i) (V j i) r) :
    MemLp (fun p => ∫ q in ball (0:Plane) R, dkernel ε a b (Y y) V w p q)
      2 (volume.restrict (ball (0:Plane) R)) ∧
    ∀ p ∈ ball 0 R, HasDerivAt (fun r => ∫ q in ball (0:Plane) R, kernel ε a b (Y r) w p q)
      (∫ q in ball (0:Plane) R, dkernel ε a b (Y y) V w p q) y := by
  have ys := mem_of_mem_nhds hs
  have bd : ∀ r ∈ s, ∀ p ∈ ball 0 R, ∀ q ∈ ball 0 R, q ≠ p →
      ‖dkernel ε a b (Y r) V w p q‖ ≤ W*(92*π*L)/m * envelope (p-q) :=
    fun r rt p hp q hq hne => dkernel_bound he he' hab hm hl hW hne (hwb q hq)
      (hr r rt p hp) (hr r rt q hq) (sepY r rt p hp q hq) (hvb q hq) (vel r rt p hp q hq)
  have hK := dmeas (ε := ε) (a := a) (b := b) (hy y ys) hv hw
  refine ⟨dominated_force_L2 hK (by positivity) (bd y ys), ?_⟩
  intro p hp
  have hi := ((field_bound (hy y ys) hw he hab hm hW hwb
    (fun j hj => (hr y ys j hj).1) (sepY y ys)).1 p hp).1
  have hi' := (show Integrable _ _ from (translated_envelope hp).1).const_mul (W*(92*π*L)/m)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r q => kernel ε a b (Y r) w p q)
    (F' := fun r q => dkernel ε a b (Y r) V w p q)
    hs ?_ hi ((dominated_force hK (by positivity) (bd y ys) hp).1.aestronglyMeasurable) ?_ hi' ?_).2
  · filter_upwards [hs] with r rt
    exact ((measurable_kernel (hy r rt) hw).comp_measurable
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_ball, Measure.ae_ne _ p] with q hq hne
    exact fun r rt => bd r rt p hp q hq hne
  · filter_upwards [ae_restrict_mem measurableSet_ball, Measure.ae_ne _ p] with q hq hne
    intro r rt
    exact pair_deriv he (lt_of_lt_of_le (by norm_num) (hr r rt q hq).1)
      (lt_of_lt_of_le (by norm_num) (hr r rt p hp).1)
      ((mul_pos hm (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm))).trans_le (sepY r rt p hp q hq)) dy
end Dust.Finite
#print axioms Dust.Finite.field_deriv
