import Ring.TubeAverageChart

noncomputable section
open Dust.Finite Dust.Clock Real MeasureTheory Filter Topology
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 600000

/-- Split Cartesian coordinates into the equatorial plane and height. -/
def avgCoords : Space ≃L[ℝ] XY × ℝ :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun x => ((x 0,x 1),x 2)
    invFun := fun p => ![p.1.1,p.1.2,p.2]
    left_inv := by intro x; funext i; fin_cases i <;> rfl
    right_inv := by intro p; rfl
    map_add' := by intro x y; rfl
    map_smul' := by intro c x; rfl }

theorem avgCoords_mp : MeasurePreserving avgCoords := by
  have h := ((MeasurePreserving.id (volume : Measure ℝ)).prod (volume_preserving_finTwoArrow ℝ)).comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2)
  exact Measure.measurePreserving_swap.comp h

variable {ε : ℝ} {Y : XY → XY}

private def labelAngle (ε : ℝ) (Y : XY → XY) (v : Space) : XY × ℝ :=
  (undo Y (sectionAt ε v),arctan (v 1 / v 0))

private theorem angle_interval {p : XY × ℝ} (hp : p ∈ avgRegion) :
    p.2 ∈ Set.Ioo (-(π / 2)) (π / 2) := by
  obtain ⟨hl,hu⟩ := abs_lt.mp hp.2
  constructor <;> linarith [two_le_pi]

private theorem labelAngle_point (he : ε ∈ Set.Ioc (0:ℝ) (1/24)) (hy : BaselineChart Y)
    (p : XY × ℝ) (hp : p ∈ avgRegion) : labelAngle ε Y (avgPoint ε Y p) = p := by
  refine Prod.ext ?_ ?_
  · change undo Y (sectionAt ε (avgPoint ε Y p)) = p.1
    rw [undo_section he hy]
    exact avgPoint_label he hy p hp
  have h := angle_interval hp
  have hr := meridian_positive hy he hp.1.le
  change arctan (avgPoint ε Y p 1 / avgPoint ε Y p 0) = p.2
  simp [avgPoint,spin,rotation,xy,atMeridian,mul_div_mul_right _ _ hr.ne',
    ← tan_eq_sin_div_cos,arctan_tan h.1 h.2]

private theorem labelAngle_diff (hy : BaselineChart Y) {v : Space} (hv : 0 < v 0) :
    DifferentiableAt ℝ (labelAngle ε Y) v := by
  have hn : v 0 ^ 2 + v 1 ^ 2 ≠ 0 := by positivity
  have hs : DifferentiableAt ℝ (sectionAt ε) v := by
    unfold sectionAt cylR
    fun_prop (disch := exact hn)
  exact (((hy.inverse.differentiable (by simp)) _).comp v hs).prodMk
    ((differentiable_arctan _).comp v (show DifferentiableAt ℝ (fun q : Space => q 1 / q 0) v by
      fun_prop (disch := exact hv.ne')))

/-- On this open sector the label and the principal angle recover all three coordinates. -/
theorem avgPoint_det (he : ε ∈ Set.Ioc (0:ℝ) (1/24)) (hy : BaselineChart Y)
    (p : XY × ℝ) (hp : p ∈ avgRegion) :
    (fderiv ℝ (avgCoords ∘ avgPoint ε Y) p).det ≠ 0 := by
  let F := avgCoords ∘ avgPoint ε Y
  let G := labelAngle ε Y ∘ avgCoords.symm
  have hF : DifferentiableAt ℝ F p :=
    avgCoords.differentiableAt.comp p ((avgPoint_smooth ε hy).differentiable (by simp) p)
  have hv : 0 < avgPoint ε Y p 0 := by
    simpa [avgPoint,spin,rotation,xy,atMeridian] using
      mul_pos (cos_pos_of_mem_Ioo (angle_interval hp)) (meridian_positive hy he hp.1.le)
  have hG : DifferentiableAt ℝ G (F p) := by
    apply DifferentiableAt.comp _ _ avgCoords.symm.differentiableAt
    unfold F
    rw [Function.comp_apply,avgCoords.symm_apply_apply]
    exact labelAngle_diff hy hv
  have hloc : G ∘ F =ᶠ[𝓝 p] id := by
    have h1 := (rad_cont.comp continuous_fst).continuousAt (x := p)
    have h2 := continuous_snd.abs.continuousAt (x := p)
    filter_upwards [h1.eventually (gt_mem_nhds hp.1),h2.eventually (gt_mem_nhds hp.2)] with q hq hq'
    simpa only [G,F,Function.comp_apply,avgCoords.symm_apply_apply,id_eq] using
      labelAngle_point he hy q ⟨hq,hq'⟩
  have h := hloc.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp p hG hF,fderiv_id] at h
  have hd := congrArg (fun A : XY × ℝ →L[ℝ] XY × ℝ => A.det) h
  change LinearMap.det ((fderiv ℝ G (F p)).toLinearMap.comp (fderiv ℝ F p).toLinearMap) =
    LinearMap.det (LinearMap.id : XY × ℝ →ₗ[ℝ] XY × ℝ) at hd
  rw [LinearMap.det_comp,LinearMap.det_id] at hd
  exact right_ne_zero_of_mul_eq_one hd

end Dust.Spectral.Spatial
