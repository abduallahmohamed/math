import Ring.ExtendedBranch

noncomputable section
open Metric MeasureTheory Set Filter
namespace Dust.Spectral

abbrev DivBall := ↥(closedBall (0 : Plane) 3)

open scoped Classical in
private def divFn (f : C(DivBall,ℝ)) (p : Plane) : ℂ :=
  if hp : p ∈ closedBall (0:Plane) 3 then (f ⟨p,hp⟩ : ℂ) else 0

private lemma divFn_bound (f : C(DivBall,ℝ)) (p : Plane) :
    ‖divFn f p‖ ≤ ‖(closedBall (0:Plane) 3).indicator (fun _ => ‖f‖) p‖ := by
  by_cases hp : p ∈ closedBall (0:Plane) 3
  · rw [divFn,dite_eq_left hp,indicator_of_mem hp,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg f)]
    exact f.norm_coe_le_norm _
  · simp [divFn,hp]

private lemma divFn_mem (f : C(DivBall,ℝ)) : MemLp (divFn f) 2 volume := by
  classical
  have hm : Measurable (divFn f) :=
    (Complex.continuous_ofReal.comp f.continuous).measurable.dite
      (measurable_const (a := (0:ℂ))) measurableSet_closedBall
  exact (memLp_indicator_const 2 measurableSet_closedBall.nullMeasurableSet ‖f‖
    (Or.inr measure_closedBall_lt_top.ne)).mono hm.aestronglyMeasurable (ae_of_all _ (divFn_bound f))

private def divLp (f : C(DivBall,ℝ)) : Coeff := (divFn_mem f).toLp _
private lemma divLp_ae (f : C(DivBall,ℝ)) : ⇑(divLp f) =ᵐ[volume] divFn f :=
  (divFn_mem f).coeFn_toLp

theorem div_cut : ∃ T : C(DivBall,ℝ) →L[ℝ] Coeff, ∀ (f : C(DivBall,ℝ)) (v : Coeff),
    (∀ᵐ p : Plane ∂volume, (∀ hp : p ∈ closedBall (0:Plane) 3, v p = (f ⟨p,hp⟩ : ℂ)) ∧
      (p ∉ closedBall (0:Plane) 3 → v p = 0)) → T f = v := by
  let A : C(DivBall,ℝ) →ₗ[ℝ] Coeff := {
    toFun := divLp
    map_add' := by
      intro f g
      apply Lp.ext
      filter_upwards [divLp_ae (f+g),divLp_ae f,divLp_ae g,Lp.coeFn_add (divLp f) (divLp g)]
        with p ha hb hc hd
      rw [ha,hd,Pi.add_apply,hb,hc]
      by_cases hp : p ∈ closedBall (0:Plane) 3 <;> simp [divFn,hp]
    map_smul' := by
      intro c f
      apply Lp.ext
      filter_upwards [divLp_ae (c • f),divLp_ae f,Lp.coeFn_smul c (divLp f)] with p ha hb hc
      change divLp (c • f) p = (c • divLp f) p
      rw [ha,hc,Pi.smul_apply,hb]
      by_cases hp : p ∈ closedBall (0:Plane) 3 <;> simp [divFn,hp,Complex.real_smul] }
  have hb (f : C(DivBall,ℝ)) : ‖A f‖ ≤ volume.real (closedBall (0:Plane) 3) ^ (1 / (2:ENNReal).toReal) * ‖f‖ := by
    let W : Lp ℝ 2 (volume : Measure Plane) :=
      indicatorConstLp 2 (measurableSet_closedBall (x := (0:Plane)) (ε := 3))
        measure_closedBall_lt_top.ne ‖f‖
    have hw : ⇑W =ᵐ[volume] (closedBall (0:Plane) 3).indicator (fun _ => ‖f‖) :=
      indicatorConstLp_coeFn
    have hn : ‖divLp f‖ ≤ ‖W‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [divLp_ae f,hw] with p hf hg
      rw [hf,hg]
      exact divFn_bound f p
    apply hn.trans
    unfold W
    rw [norm_indicatorConstLp (by norm_num) (by norm_num),Real.norm_of_nonneg (norm_nonneg f),mul_comm]
  refine ⟨A.mkContinuous _ hb,?_⟩
  intro f v hv
  change divLp f = v
  apply Lp.ext
  filter_upwards [divLp_ae f,hv] with p hf hp
  rw [hf]
  by_cases hs : p ∈ closedBall (0:Plane) 3
  · rw [divFn,dite_eq_left hs,hp.1 hs]
  · rw [divFn,dite_eq_right hs,hp.2 hs]

end Dust.Spectral
