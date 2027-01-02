import Ring.ShiftStrong
import Ring.ShapeChart
import Ring.EmbedC1

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
namespace Dust.Spectral
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
variable {r : ℝ}

private theorem deriv_of_segment {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : E → F) (D : E → E →L[ℝ] F) (h : Continuous D)
    (hs : ∀ x d, (∫ t in (0:ℝ)..1, D (x + t • d) d) = f (x+d) - f x) (x : E) :
    HasFDerivAt f (D x) x := by
  rw [hasFDerivAt_iff_isLittleO]
  apply Asymptotics.IsLittleO.of_bound
  intro c hc
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (h.continuousAt (x := x)) c hc
  filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
  let d := y - x
  have ht : Continuous (fun t : ℝ => D (x+t • d) d) :=
    (h.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  have he : f y - f x - D x d = ∫ t in (0:ℝ)..1, D (x + t • d) d - D x d := by
    rw [intervalIntegral.integral_sub (ht.intervalIntegrable _ _) intervalIntegrable_const,
      hs,intervalIntegral.integral_const]
    simp [d]
  rw [he]
  have hbound : ∀ t ∈ uIoc (0:ℝ) 1, ‖D (x + t • d) d - D x d‖ ≤ c * ‖d‖ := by
    intro t ht
    rw [uIoc_of_le zero_le_one] at ht
    have hm : dist (x + t • d) x < δ := by
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt
        (show ‖d‖ < δ by simpa [Metric.mem_ball,dist_eq_norm,d] using hy)
    have h' := hd hm
    rw [dist_eq_norm] at h'
    exact ((D (x+t • d) - D x).le_opNorm d).trans
      (mul_le_mul_of_nonneg_right h'.le (norm_nonneg _))
  simpa [d] using intervalIntegral.norm_integral_le_of_norm_le_const hbound

def shiftLower (r : ℝ) : Coeff →L[ℝ] Coeff :=
  (ContinuousLinearMap.fst ℝ Coeff Coeff).comp
    ((inclusion (show r-1 ≤ r by linarith)).comp (ContinuousLinearMap.inl ℝ Coeff Coeff))

def shiftD (r : ℝ) (x : Coeff) (v : Plane) : Plane →L[ℝ] Coeff :=
  (innerSL ℝ (axes 0)).smulRight (planeShift v (partialOp r 0 x)) +
    (innerSL ℝ (axes 1)).smulRight (planeShift v (partialOp r 1 x))

theorem shiftD_cont (r : ℝ) (x : Coeff) : Continuous (shiftD r x) := by
  let L := ContinuousLinearMap.smulRightL ℝ ℝ ℝ Plane Coeff
  exact ((L (innerSL ℝ (axes 0))).continuous.comp (planeShift_strong (partialOp r 0 x))).add
    ((L (innerSL ℝ (axes 1))).continuous.comp (planeShift_strong (partialOp r 1 x)))

theorem shiftD_point (hr : 1 < r-1) (x : Coeff) (v d p : Plane) :
    sobolevEmbed hr (shiftD r x v d) p =
      fderiv ℝ (fun a => sobolevEmbed (show 1 < r by linarith) x a) (p+v) d := by
  let f := fun a => sobolevEmbed (show 1 < r by linarith) x a
  have hd := ((embed_c1 hr x).differentiable one_ne_zero (p+v)).hasFDerivAt
  have he (i : Fin 2) : fderiv ℝ f (p+v) (axes i) = sobolevEmbed hr (partialOp r i x) (p+v) := by
    have hu : HasDerivAt (fun t : ℝ => p + v + t • axes i) (axes i) 0 := by
      simpa using (((hasDerivAt_id' (0:ℝ)).smul_const (axes i)).const_add (p+v))
    have hm := (show HasFDerivAt f (fderiv ℝ f (p+v)) (p+v+(0:ℝ) • axes i) by simpa using hd)
    exact (hm.comp_hasDerivAt (0:ℝ) hu).unique (embed_derivative hr x i (p+v))
  have hu := congrArg (fderiv ℝ f (p+v)) (axes.sum_repr' d)
  rw [Fin.sum_univ_two,map_add,map_smul,map_smul,he,he] at hu
  change _ = fderiv ℝ f (p+v) d
  rw [← hu]
  simp [shiftD,planeShift_apply]

theorem planeShift_deriv (hr : 1 < r-1) (x : Coeff) (v : Plane) :
    HasFDerivAt (fun u => planeShift u (shiftLower r x)) (shiftD r x v) v := by
  apply deriv_of_segment _ _ (shiftD_cont r x)
  intro u d
  apply sobolevEmbed_injective hr
  ext p : 1
  let A := (BoundedContinuousFunction.evalCLM ℝ p).comp (sobolevEmbed hr)
  have hc : Continuous (fun t : ℝ => shiftD r x (u + t • d) d) :=
    ((shiftD_cont r x).comp
      (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  let f := fun a => sobolevEmbed (show 1 < r by linarith) x a
  have hp (t : ℝ) :
      HasDerivAt (fun s : ℝ => f (p + (u + s • d))) (A (shiftD r x (u+t • d) d)) t := by
    have hu : HasDerivAt (fun s : ℝ => p + (u + s • d)) d t := by
      simpa using ((((hasDerivAt_id' t).smul_const d).const_add u).const_add p)
    change HasDerivAt _ (sobolevEmbed hr (shiftD r x (u+t • d) d) p) t
    rw [shiftD_point hr]
    exact (((embed_c1 hr x).differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t hu
  change A (∫ t in (0:ℝ)..1, shiftD r x (u + t • d) d) = _
  rw [← A.intervalIntegral_comp_comm (hc.intervalIntegrable _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hp t)
      ((A.continuous.comp hc).intervalIntegrable _ _)]
  have hl (w : Plane) : sobolevEmbed hr (shiftLower r x) w = f w :=
    lower_embed hr (by linarith : 1 < r) (by linarith) (x,0) w
  simp only [one_smul,zero_smul,add_zero,map_sub,sub_apply,planeShift_apply,hl]

theorem planeShift_c1 (hr : 1 < r-1) (x : Coeff) :
    ContDiff ℝ 1 (fun v => planeShift v (shiftLower r x)) := by
  exact contDiff_one_iff_fderiv.mpr ⟨fun v => (planeShift_deriv hr x v).differentiableAt,by
    rw [show fderiv ℝ (fun u => planeShift u (shiftLower r x)) = shiftD r x from
      funext fun v => (planeShift_deriv hr x v).fderiv]
    exact shiftD_cont r x⟩

theorem shiftD_axis (r : ℝ) (x : Coeff) (v : Plane) (i : Fin 2) :
    shiftD r x v (axes i) = planeShift v (partialOp r i x) := by
  fin_cases i <;> simp [shiftD,axes.inner_eq_ite]

end Dust.Spectral
