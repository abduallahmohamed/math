import Ring.ArcSystem
import Ring.ArcKernel
import Ring.ArcPrimitive
import Ring.ArcGates
noncomputable section
open Dust.Finite Real Set
namespace Dust.Spectral

lemma arc_extend_value (f : ArcPath) (t : ArcTime) : pathExtend f t = f t := by
  unfold pathExtend
  rw [projIcc_of_mem _ t.property]

lemma arc_system_zero {J L : ArcPath →L[ℝ] ArcPath}
    (hj : ∀ (f : ArcPath) (t : ArcTime), (J f) t = ∫ s in (0:ℝ)..t.val, pathExtend f s)
    (hl : ∀ (f : ArcPath) (t : ArcTime), (L f) t = vacuumODE t.val (f t))
    (x : ArcData) (hx : arcSystem J L x = 0) : x = 0 := by
  obtain ⟨f,b⟩ := x
  change (f - arcLaunch b - J (L f),gate (f arcEnd)) = (0,0) at hx
  obtain ⟨h,he⟩ := Prod.mk.inj hx
  have hf := eq_add_of_sub_eq (sub_eq_zero.mp h)
  have eq (t : ℝ) (ht : t ∈ Icc (0:ℝ) π) :
      pathExtend f t = (∫ s in (0:ℝ)..t, pathExtend (L f) s) + launch b := by
    rw [arc_extend_value f ⟨t,ht⟩,← hj (L f) ⟨t,ht⟩]
    exact DFunLike.congr_fun hf ⟨t,ht⟩
  have h0 : pathExtend f 0 = launch b := by
    rw [eq 0 arcStart.property,intervalIntegral.integral_same,zero_add]
  have hc : Continuous (pathExtend (L f)) := (L f).continuous.comp continuous_projIcc
  have d (t : ℝ) (ht : t ∈ Icc (0:ℝ) π) :
      HasDerivWithinAt (pathExtend f) (vacuumODE t (pathExtend f t)) (Icc 0 π) t := by
    have ht' := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
    have v : vacuumODE t (pathExtend f t) = pathExtend (L f) t := by
      rw [arc_extend_value f ⟨t,ht⟩, arc_extend_value (L f) ⟨t,ht⟩,hl]
    rw [v]
    exact (ht'.add_const (launch b)).hasDerivWithinAt.congr eq (eq t ht)
  have z := arc_kernel d (by rw [h0]; rfl) ((congrArg gate (arc_extend_value f arcEnd)).trans he)
  have zb := h0.symm.trans (z 0 arcStart.property)
  exact Prod.ext (ContinuousMap.ext fun t => (arc_extend_value f t).symm.trans (z t t.property))
    (Prod.ext (congrArg (fun y : OrbitState => y.1.1) zb)
      (congrArg (fun y : OrbitState => y.2.2) zb))

theorem arc_inverse :
    ∃ J L : ArcPath →L[ℝ] ArcPath,
      (∀ (f : ArcPath) (t : ArcTime), (J f) t = ∫ s in (0:ℝ)..t.val, pathExtend f s) ∧
      (∀ (f : ArcPath) (t : ArcTime), (L f) t = vacuumODE t.val (f t)) ∧
      ∃ T : ArcData ≃L[ℝ] ArcData, ∀ x, T x = arcSystem J L x := by
  obtain ⟨J,c,hj⟩ := arc_primitive
  obtain ⟨L,hl⟩ := arc_linear
  have hz := arc_system_zero hj hl
  have hi : Function.Injective (arcSystem J L) := (injective_iff_map_eq_zero _).mpr hz
  exact ⟨J,L,hj,hl,ContinuousLinearEquiv.ofBijective (arcSystem J L)
    (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr (arc_system_surj J L c hz)),
    fun _ => rfl⟩
end Dust.Spectral
