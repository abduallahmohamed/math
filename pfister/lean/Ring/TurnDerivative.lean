import Ring.ModeTurn

noncomputable section
open Dust.Finite Dust.Spectral MeasureTheory Set Filter Topology
open scoped NNReal
namespace Dust.Clock
variable {a : ℝ} {h : 1 < a} {r : ℝ} {K : ℝ≥0}

lemma turn_lip {Z : XY → ℂ} (hz : LipschitzWith K Z) (θ : ℝ) :
    ∃ L : ℝ≥0, LipschitzWith L (turnInput θ Z) := by
  obtain ⟨M,hm⟩ := turnXY_lip θ
  refine ⟨K*M,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  unfold turnInput
  rw [dist_eq_norm,← mul_sub,norm_mul,norm_inv,norm_circleMap_zero,abs_one,inv_one,one_mul,
    ← dist_eq_norm]
  exact (hz.comp hm).dist_le_mul x y

lemma turned_sample (V : XY → XY) (θ r t : ℝ) :
    (∫ y, logSample (t • V) (turnXY θ (r,0)) y) =
      (circleMap 0 1 θ)⁻¹ * axisForce normalizedWeight (turnInput θ (asC ∘ V)) r t := by
  unfold axisForce
  rw [← turnXY_integral θ,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  have hn : circleMap 0 1 θ ≠ 0 := by simp
  have he : asC (turnXY θ (r,0) - turnXY θ y) = circleMap 0 1 θ * ((r:ℂ)-asC y) := by
    change asC (turnXY θ (r,0)) - asC (turnXY θ y) = _
    rw [asC_turnXY,asC_turnXY,← mul_sub]
    rfl
  have hg : asC (deform (t • V) (turnXY θ (r,0))) - asC (deform (t • V) (turnXY θ y)) =
      circleMap 0 1 θ * gap (turnInput θ (asC ∘ V)) r t y := by
    rw [deform_gap,he]
    simp only [gap,turnInput,Function.comp_apply]
    field_simp
  rw [logSample,hg,mul_inv,density,rad_turnXY]
  ring

theorem turned_deriv {V : XY → XY} (hr : r ∈ Ioc (0:ℝ) 2) (θ : ℝ)
    (hv : Continuous V) (hz : LipschitzWith K (asC ∘ V)) {F : ℝ → DiskVector h}
    (he : ∀ᶠ t : ℝ in 𝓝 0, DiskForceEq h (F t) (t • V) density (flatPart 1 0) (flatPart 0 1)) :
    HasDerivAt (fun t => encode (vectorValue h (F t) (turnXY θ (r,0))))
      ((circleMap 0 1 θ)⁻¹ * ∫ y, modeKernel normalizedWeight (turnInput θ (asC ∘ V)) r y) 0 := by
  obtain ⟨_,hl⟩ := turn_lip hz θ
  apply ((normalizedWeight_spec.1.axis_derivative hl hr).const_mul _).congr_of_eventuallyEq
  have hs : ∀ᶠ t : ℝ in 𝓝 0, |t| * K < 1/2 :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp)
  filter_upwards [hs,he] with t ht hh
  rw [point_sample (show Continuous (t • V) from continuous_const.smul hv)
    (small_separated hz ht) hh _ (turned_mem hr θ)]
  exact turned_sample V θ r t

end Dust.Clock
