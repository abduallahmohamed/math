import Ring.DiskVariation
import Ring.Remainder

noncomputable section
open MeasureTheory Set Real Metric Filter Topology EuclideanGeometry
open scoped RealInnerProductSpace
namespace Dust.Finite
open Dust.Force

lemma project_diff (a b : ℝ) (X V : Plane → Plane) (w : Plane → ℝ) (p q : Plane)
    (hne : X p - X q ≠ 0) :
    let x := X p-X q
    let v := V p-V q
    project a b (logVariation w X V p q) = w q *
      ((a*v 0+b*v 1)/(x 0^2+x 1^2) -
        2*(a*x 0+b*x 1)*(x 0*v 0+x 1*v 1)/(x 0^2+x 1^2)^2) := by
  let x := X p-X q
  let v := V p-V q
  have eq := congrArg (project a b) (variation_identity hne v)
  have ip : ⟪x, v⟫ = x 0*v 0+x 1*v 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [mul_comm]
  have hx : 0 < x 0^2+x 1^2 := (coords x) ▸ sq_pos_of_pos (norm_pos_iff.mpr hne)
  have px : project a b (inversion 0 1 x) = (a*x 0+b*x 1)/(x 0^2+x 1^2) := by
    simpa [logKernel, x] using project_log a b (fun _ => 1) X p q
  have pv : project a b v = a*v 0+b*v 1 := rfl
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, coords x, ip, px, pv] at eq
  dsimp only [logVariation]
  rw [map_smul, smul_eq_mul]
  congr 1
  change project a b (fderiv ℝ (inversion 0 1) x v) = (a*v 0+b*v 1)/(x 0^2+x 1^2) - 2*(a*x 0+b*x 1)*(x 0*v 0+x 1*v 1)/(x 0^2+x 1^2)^2
  field_simp at eq ⊢
  linear_combination eq

variable {a b R m W L : ℝ} {X V : Plane → Plane} {w : Plane → ℝ}
variable (hx : Measurable X) (hv : Measurable V) (hw : Measurable w)
    (hu : a^2 + b^2 ≤ 1) (hm : 0 < m) (hW : 0 ≤ W) (hl : 0 < L)
    (hwb : ∀ q ∈ ball 0 R, ‖w q‖ ≤ W)
    (hvb : ∀ q ∈ ball 0 R, |V q 0| ≤ L)
    (hr : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ p ∈ ball 0 R, 1/2 ≤ 1 + ε * X p 0 ∧ 1 + ε * X p 0 ≤ 2)
    (hs : ∀ p ∈ ball 0 R, ∀ q ∈ ball 0 R, m * ‖p-q‖ ≤ ‖X p - X q‖)
    (hvel : ∀ p ∈ ball 0 R, ∀ q ∈ ball 0 R, ‖V p-V q‖ ≤ L * ‖X p-X q‖)
include hu hm hW hl hwb hvb hr hs hvel in
theorem dkernel_envelope :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ p ∈ ball 0 R, ∀ q ∈ ball 0 R, q ≠ p →
    ‖dkernel ε a b X V w p q‖ ≤ W*(92*π*L)/m * envelope (p-q) := by
  have hi : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hi.eventually (ge_mem_nhds zero_lt_one), hr] with ε he he' h
  exact fun p hp q hq hne => dkernel_bound he he' hu hm hl hW hne (hwb q hq) (h p hp)
    (h q hq) (hs p hp q hq) (hvb q hq) (hvel p hp q hq)

include hx hv hw hu hm hW hl hwb hvb hr hs hvel
theorem dfield_limit {p : Plane} (hp : p ∈ ball 0 R) :
    Tendsto (fun ε => ∫ q in ball (0:Plane) R, dkernel ε a b X V w p q) (𝓝[>] (0:ℝ))
      (𝓝 (∫ q in ball (0:Plane) R, project a b (logVariation w X V p q))) := by
  have hint := (show Integrable _ _ from (translated_envelope hp).1).const_mul (W*(92*π*L)/m)
  apply tendsto_integral_filter_of_dominated_convergence _ _ _ hint
  · filter_upwards [ae_restrict_mem measurableSet_ball, Measure.ae_ne _ p] with q hq hne
    have hd := (mul_pos hm (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm))).trans_le (hs p hp q hq)
    rw [project_diff a b X V w p q (norm_pos_iff.mp hd)]
    exact (variation_limit (s := X q 0) (v := V q 0) (u := (V p-V q) 0) (w := (V p-V q) 1)
      (x := (X p-X q) 0) (z := (X p-X q) 1) hu ((coords _) ▸ sq_pos_of_pos hd)).const_mul (w q)
  · exact Eventually.of_forall fun ε =>
      ((dmeas (ε := ε) (a := a) (b := b) hx hv hw).comp_measurable
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · filter_upwards [dkernel_envelope hu hm hW hl hwb hvb hr hs hvel] with ε he
    filter_upwards [ae_restrict_mem measurableSet_ball, Measure.ae_ne _ p] with q hq hne
    exact he p hp q hq hne

/-- For each fixed Lipschitz displacement the first variation converges in
mean square. The conclusion does not quantify uniformly over displacements. -/
theorem dfield_limit_L2 :
    Tendsto (fun ε => ∫ p in ball (0:Plane) R,
      ‖(∫ q in ball (0:Plane) R, dkernel ε a b X V w p q) -
        (∫ q in ball (0:Plane) R, project a b (logVariation w X V p q))‖ ^ 2)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let C := W * (92*π*L) / m * budget R
  have he : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ p ∈ ball (0:Plane) R,
      ‖∫ q in ball (0:Plane) R, dkernel ε a b X V w p q‖ ≤ C := by
    filter_upwards [dkernel_envelope hu hm hW hl hwb hvb hr hs hvel] with ε he
    exact fun p hp => (dominated_force (dmeas hx hv hw) (by positivity) he hp).2
  have h0 := fun p hp => dfield_limit hx hv hw hu hm hW hl hwb hvb hr hs hvel (p := p) hp
  have hi : IntegrableOn (fun _ : Plane => (C+C)^2) (ball 0 R) :=
    integrableOn_const measure_ball_lt_top.ne
  have zero : (0:ℝ) = ∫ _ in ball (0:Plane) R, (0:ℝ) := by simp
  conv_rhs => rw [zero]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (C+C)^2) _ _ hi
  · filter_upwards [ae_restrict_mem measurableSet_ball] with p hp
    simpa using (((h0 p hp).sub
      (tendsto_const_nhds (x := ∫ q in ball (0:Plane) R, project a b (logVariation w X V p q)))).norm.pow 2)
  · apply Eventually.of_forall
    intro ε
    have hF := (dmeas (ε := ε) (a := a) (b := b) hx hv hw).integral_prod_right
      (ν := volume.restrict (ball (0 : Plane) R))
    have hgm : StronglyMeasurable (Function.uncurry (fun p q => project a b (logVariation w X V p q))) :=
      (project a b).continuous.comp_stronglyMeasurable (logVariation_measurable hw hx hv)
    have hG := hgm.integral_prod_right (ν := volume.restrict (ball (0 : Plane) R))
    exact ((hF.sub hG).norm.pow 2).aestronglyMeasurable
  · filter_upwards [he] with ε h
    filter_upwards [ae_restrict_mem measurableSet_ball] with p hp
    have hb := le_of_tendsto (h0 p hp).norm (he.mono fun _ hh => hh p hp)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add (h p hp) hb)) 2
end Dust.Finite
#print axioms Dust.Finite.dfield_limit_L2
