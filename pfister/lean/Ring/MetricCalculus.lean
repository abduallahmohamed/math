import Ring.GaugeSmooth
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
noncomputable section
open scoped ContDiff
open ContinuousLinearMap
namespace Dust.Spectral
set_option maxHeartbeats 900000
variable {g : Metric} {f : Fields}

def metricD (g : Metric) (i j k : Index) := partialD i (fun x => g x j k)
def metricDD (g : Metric) (a i j k : Index) := partialD a (metricD g i j k)
def lowerSlot (g : Metric) (l b c : Index) (x : Space) :=
  (metricD g b l c x + metricD g c l b x - metricD g l b c x) / 2

lemma slot_sum {v : Index → Space → ℝ} (hv : ∀ i, ContDiff ℝ ∞ (v i))
    (a : Index) (x : Space) :
    partialD a (fun y => ∑ i, v i y) x = ∑ i, partialD a (v i) x := by
  have hd : HasFDerivAt (fun y => ∑ i, v i y) (∑ i, fderiv ℝ (v i) x) x :=
    HasFDerivAt.fun_sum fun i _ => ((hv i).differentiable (by simp) x).hasFDerivAt
  simp only [partialD,hd.fderiv,sum_apply]

lemma slot_product {u v : Space → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (a : Index) (x : Space) : partialD a (fun y => u y * v y) x =
    partialD a u x * v x + u x * partialD a v x := by
  have hd := ((hu.differentiable (by simp) x).hasFDerivAt.fun_mul
    (hv.differentiable (by simp) x).hasFDerivAt)
  simp only [partialD,hd.fderiv,add_apply,smul_apply,smul_eq_mul]
  ring

variable (hg : ∀ i j, ContDiff ℝ ∞ (fun x => g x i j))
include hg

lemma metricD_smooth (i j k : Index) : ContDiff ℝ ∞ (metricD g i j k) :=
  smooth_stationary_partial (hg j k) i

lemma lowerSlot_smooth (l b c : Index) : ContDiff ℝ ∞ (lowerSlot g l b c) :=
  (((metricD_smooth hg b l c).add (metricD_smooth hg c l b)).sub
    (metricD_smooth hg l b c)).div_const 2

lemma metricDD_swap (a i j k : Index) (x : Space) :
    metricDD g a i j k x = metricDD g i a j k x := by
  have hd := (((hg j k).fderiv_right (m:=∞) (by simp)).differentiable (by simp) x).hasFDerivAt
  have hs := (hg j k).contDiffAt.isSymmSndFDerivAt (x:=x) (by simp)
    (spacePart (basis a)) (spacePart (basis i))
  unfold metricDD metricD partialD
  rw [(hd.clm_apply (hasFDerivAt_const (spacePart (basis i)) x)).fderiv,
    (hd.clm_apply (hasFDerivAt_const (spacePart (basis a)) x)).fderiv]
  simp [hs]

lemma lowerSlot_partial (a l b c : Index) (x : Space) :
    partialD a (lowerSlot g l b c) x =
    (metricDD g a b l c x + metricDD g a c l b x - metricDD g a l b c x) / 2 := by
  have h (i j k : Index) := ((metricD_smooth hg i j k).differentiable (by simp) x).hasFDerivAt
  have hd := (((h b l c).fun_add (h c l b)).fun_sub (h l b c)).mul_const (2:ℝ)⁻¹
  unfold lowerSlot metricDD partialD
  simp only [div_eq_mul_inv]
  rw [hd.fderiv]
  simp [mul_comm]
end Dust.Spectral
