import Ring.AverageCore
import Ring.FiberIntegral

noncomputable section
open Dust.Finite MeasureTheory
open scoped ContDiff
namespace Dust.Spectral.Spatial
variable {Y : XY → XY}

theorem avg_smooth (ε : ℝ) (hy : BaselineChart Y) (χ : AvgCut)
    {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fiberAvg ε Y χ f) ∧ HasCompactSupport (fiberAvg ε Y χ f) :=
  fiber_smooth (g := χ.val * (f ∘ avgPoint ε Y))
    (χ.smooth.mul (hf.comp (avgPoint_smooth ε hy))) χ.compact.mul_right

private def avg_der (χ : AvgCut) (v : XY) : AvgCut where
  val := fun p => fderiv ℝ χ.val p (v,0)
  smooth := (χ.smooth.fderiv_right (by simp)).clm_apply contDiff_const
  compact := χ.compact.fderiv_apply ℝ _
  supp := (tsupport_fderiv_apply_subset ℝ _).trans χ.supp

private def avg_coeff (ε : ℝ) (hy : BaselineChart Y) (χ : AvgCut) (v : XY)
    (j : Fin 3) : AvgCut where
  val := χ.val * (fun p => fderiv ℝ (avgPoint ε Y) p (v,0) j)
  smooth := χ.smooth.mul (contDiff_pi.mp
    (((avgPoint_smooth ε hy).fderiv_right (by simp : ∞ + 1 ≤ (∞ : ℕ∞ω))).clm_apply
      (contDiff_const (c := (v,(0:ℝ))))) j)
  compact := χ.compact.mul_right
  supp := tsupport_mul_subset_left.trans χ.supp

private theorem avg_integrable (ε : ℝ) (hy : BaselineChart Y) (χ : AvgCut)
    {f : Space → ℝ} (hf : Continuous f) (z : XY) :
    Integrable (fun t : ℝ => χ.val (z,t) * f (avgPoint ε Y (z,t))) := by
  have h : Continuous (fun t : ℝ => (z,t)) := continuous_const.prodMk continuous_id
  have hc : HasCompactSupport (fun t : ℝ => χ.val (z,t)) := by
    apply HasCompactSupport.of_support_subset_isCompact (χ.compact.isCompact.image continuous_snd)
    intro t ht
    exact ⟨(z,t),subset_tsupport _ ht,rfl⟩
  exact ((χ.smooth.continuous.comp h).mul
    (hf.comp ((avgPoint_smooth ε hy).continuous.comp h))).integrable_of_hasCompactSupport hc.mul_right

theorem avg_chain (ε : ℝ) (hy : BaselineChart Y) (χ : AvgCut) (v : XY) :
    ∃ d : AvgCut, ∃ c : Fin 3 → AvgCut, ∀ f : Space → ℝ, ContDiff ℝ ∞ f →
      labelDir v (fiberAvg ε Y χ f) =
      fiberAvg ε Y d f + ∑ j : Fin 3, fiberAvg ε Y (c j) (partialD j.succ f) := by
  let d := avg_der χ v
  let c := avg_coeff ε hy χ v
  refine ⟨d,c,?_⟩
  intro f hf
  have hp := avgPoint_smooth ε hy
  have hd := χ.smooth.mul (hf.comp hp)
  have hdir := fiber_dir (g := χ.val * (f ∘ avgPoint ε Y)) hd χ.compact.mul_right v
  change labelDir v (fiberAvg ε Y χ f) = _ at hdir
  rw [hdir]
  funext z
  have hi (j : Fin 3) := avg_integrable ε hy (c j) (partial_continuous
    (hf.of_le (by simp)) j) z
  have h0 := avg_integrable ε hy d hf.continuous z
  simp only [Pi.add_apply,Finset.sum_apply,fiberAvg]
  rw [← integral_finsetSum _ (fun j _ => hi j),← integral_add h0
    (integrable_finsetSum _ (fun j _ => hi j))]
  apply integral_congr_ae
  filter_upwards with t
  have hχ := χ.smooth.differentiable (by simp) (z,t)
  have hm := hp.differentiable (by simp) (z,t)
  have h := hf.differentiable (by simp) (avgPoint ε Y (z,t))
  rw [fderiv_mul hχ (h.comp _ hm),fderiv_comp _ h hm,add_apply,
    smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,
    ContinuousLinearMap.comp_apply,direction_spatial,add_comm]
  simp only [d,c,avg_der,avg_coeff,Pi.mul_apply,Function.comp_apply,Finset.mul_sum,mul_assoc]
  rw [mul_comm (f (avgPoint ε Y (z,t)))]

end Dust.Spectral.Spatial
