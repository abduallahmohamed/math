import Ring.CompactSelection
import Ring.MovingVariation

noncomputable section
open MeasureTheory Real Metric Set Filter Topology
namespace Dust.Finite
open Dust.Force
variable {a b R B m W L : ℝ} {p q : Plane}

def response (a b x z u w : ℝ) :=
  (a*u+b*w)/(x^2+z^2) - 2*(a*x+b*z)*(x*u+z*w)/(x^2+z^2)^2

theorem coefficient_limit (f : ℝ → Perturbation R B m W L)
    (hp : p ∈ ball 0 R) (hq : q ∈ ball 0 R) (hn : q ≠ p)
    (hm : 0 < m) (hu : a^2+b^2 ≤ 1) (v u w : ℝ) :
    Tendsto (fun ε =>
      let x := (f ε).X p - (f ε).X q
      diffForce ε (1+ε*(f ε).X q 0) a b (x 0) (x 1) v u w -
        response a b (x 0) (x 1) u w) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let K := closedBall (0 : Plane × Plane) B ∩ {y | m*‖p-q‖ ≤ ‖y.1-y.2‖}
  have hc : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const (by fun_prop))
  let g := fun ε => ((f ε).X p, (f ε).X q)
  have hmem (ε : ℝ) : g ε ∈ K := by
    refine ⟨?_, (f ε).stretch p hp q hq⟩
    rw [mem_closedBall, dist_zero_right, Prod.norm_def]
    exact max_le ((f ε).bound p hp) ((f ε).bound q hq)
  refine selected_compact (F := fun ε y =>
    diffForce ε (1+ε*y.2 0) a b ((y.1-y.2) 0) ((y.1-y.2) 1) v u w -
      response a b ((y.1-y.2) 0) ((y.1-y.2) 1) u w) hc g hmem ?_
  intro y hy e he h
  have hd := (mul_pos hm (norm_pos_iff.mpr (sub_ne_zero.mpr hn.symm))).trans_le hy.2
  have hd' : 0 < (y.1-y.2) 0 ^ 2 + (y.1-y.2) 1 ^ 2 := (coords _) ▸ sq_pos_of_pos hd
  have hs := (show Continuous (fun t : Plane × Plane => t.2 0) by fun_prop).continuousAt.tendsto.comp h
  have hx (j : Fin 2) := (show Continuous
    (fun t : Plane × Plane => (t.1-t.2) j) by fun_prop).continuousAt.tendsto.comp h
  have h1 := variation_moving (v := v) (u := u) (w := w) he hs (hx 0) (hx 1) hu hd'
  have h2 : ContinuousAt (fun t : Plane × Plane =>
      response a b ((t.1-t.2) 0) ((t.1-t.2) 1) u w) y := by
    unfold response
    have nz := hd'.ne'
    have nz' := pow_ne_zero 2 nz
    fun_prop (disch := assumption)
  have hh := h1.sub (h2.tendsto.comp h)
  unfold response at hh
  simp only [Function.comp_apply, sub_self] at hh
  exact hh

theorem common_radii :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i : Perturbation R B m W L, ∀ p ∈ ball 0 R,
      1/2 ≤ 1+ε*i.X p 0 ∧ 1+ε*i.X p 0 ≤ 2 := by
  have ht : Tendsto (fun ε : ℝ => ε * B) (𝓝[>] (0:ℝ)) (𝓝 (0 * B)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.mul_const B)
  filter_upwards [self_mem_nhdsWithin, ht.eventually (gt_mem_nhds
    (show 0 * B < 1/2 by norm_num))] with ε hε he
  change 0 < ε at hε
  change ε * B < 1/2 at he
  intro i p hp
  have h0 : |i.X p 0| ≤ B := (PiLp.norm_apply_le _ _).trans (i.bound p hp)
  have h1 := mul_le_mul_of_nonneg_left (abs_le.mp h0).1 hε.le
  have h2 := mul_le_mul_of_nonneg_left (abs_le.mp h0).2 hε.le
  constructor <;> linarith

theorem selected_variation (f : ℝ → Perturbation R B m W L)
    (hp : p ∈ ball 0 R) (hq : q ∈ ball 0 R) (hn : q ≠ p)
    (hm : 0 < m) (hl : 0 < L) (hu : a^2+b^2 ≤ 1) :
    Tendsto (fun ε => dkernel ε a b (f ε).X (f ε).d.V (f ε).d.w p q -
      project a b (logVariation (f ε).d.w (f ε).X (f ε).d.V p q))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h (j : Fin 2) (ε : ℝ) : ‖((f ε).d.V p-(f ε).d.V q) j‖ ≤ L*(B+B) := by
    refine (PiLp.norm_apply_le _ j).trans (((f ε).d.vel p hp q hq).trans ?_)
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add ((f ε).bound p hp) ((f ε).bound q hq))) hl.le
  have hv (ε : ℝ) : ‖(f ε).d.V q 0‖ ≤ L := (f ε).d.vb q hq
  have c := coefficient_limit f hp hq hn hm hu
  have ht := ((selection_mul hv (c 1 0 0)).add (selection_mul (h 0) (c 0 1 0))).add
    (selection_mul (h 1) (c 0 0 1))
  rw [zero_add, zero_add] at ht
  apply (selection_mul (fun ε => (f ε).d.wb q hq) ht).congr'
  filter_upwards [self_mem_nhdsWithin, common_radii (R := R) (B := B) (m := m)
    (W := W) (L := L)] with ε he hr
  have hd := (mul_pos hm (norm_pos_iff.mpr (sub_ne_zero.mpr hn.symm))).trans_le
    ((f ε).stretch p hp q hq)
  have hs : 0 < 1+ε*(f ε).X q 0 := lt_of_lt_of_le (by norm_num) (hr (f ε) q hq).1
  have hr' : 0 < 1+ε*(f ε).X q 0 + ε*((f ε).X p-(f ε).X q) 0 := by
    rw [PiLp.sub_apply]
    linarith [(hr (f ε) p hp).1]
  rw [project_diff a b _ _ _ p q (norm_pos_iff.mp hd), dkernel,
    pair_linear (v := (f ε).d.V q 0) hs hr' he ((coords _) ▸ sq_pos_of_pos hd)]
  unfold response
  ring

theorem joint_variation (hu : a^2+b^2 ≤ 1) (hm : 0 < m) (hW : 0 ≤ W)
    (hl : 0 < L) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i : Perturbation R B m W L,
      let K := dkernel ε a b i.X i.d.V i.d.w
      let J := fun p q => project a b (logVariation i.d.w i.X i.d.V p q)
      IntegrableOn (fun p => ‖fieldError R K J p‖^2) (ball 0 R) ∧ squaredError R K J < η := by
  refine uniform_integral
    (K := fun ε (i : Perturbation R B m W L) => dkernel ε a b i.X i.d.V i.d.w)
    (J := fun i p q => project a b (logVariation i.d.w i.X i.d.V p q))
    (C := W*(92*π*L)/m) (by positivity) (fun _ i => dmeas i.hx i.d.hv i.d.hw)
    (fun i => (project a b).continuous.comp_stronglyMeasurable
      (logVariation_measurable i.d.hw i.hx i.d.hv)) ?_ ?_ hη
  · have hi : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hi.eventually (ge_mem_nhds zero_lt_one),
      common_radii (R := R) (B := B) (m := m) (W := W) (L := L)] with ε he he' h
    exact fun i p hp q hq hne => dkernel_bound he he' hu hm hl hW hne (i.d.wb q hq) (h i p hp)
      (h i q hq) (i.stretch p hp q hq) (i.d.vb q hq) (i.d.vel p hp q hq)
  exact fun f _ hp _ hq hn => selected_variation f hp hq hn hm hl hu
end Dust.Finite
#print axioms Dust.Finite.joint_variation
