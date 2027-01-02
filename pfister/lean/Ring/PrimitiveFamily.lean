import Ring.AnnularCorrection
import Mathlib.MeasureTheory.Integral.DominatedConvergence
noncomputable section
open MeasureTheory
namespace Dust.Spectral
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}

structure Family (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (N : ℕ) where
  val : E → ℝ → ℝ
  cont : Continuous (Function.uncurry val)
  diff : ∀ x, ContDiff ℝ N (val x)
  add : ∀ x y r, val (x+y) r = val x r + val y r
  scale : ∀ (t : ℝ) x r, val (t • x) r = t * val x r

lemma primitive_diff {f : ℝ → ℝ} (hf : ContDiff ℝ N f) (c : ℝ) :
    ContDiff ℝ (↑(N+1:ℕ)) (fun r => ∫ s in c..r, f s) := by
  have hd (r : ℝ) := intervalIntegral.integral_hasDerivAt_right
    (hf.continuous.intervalIntegrable c r) hf.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
    hf.continuous.continuousAt
  rw [Nat.cast_add,Nat.cast_one,contDiff_succ_iff_deriv]
  refine ⟨fun r => (hd r).differentiableAt,by simp,?_⟩
  rw [show deriv (fun r => ∫ s in c..r, f s) = f from funext fun r => (hd r).deriv]
  exact hf

def Family.primitive (F : Family E N) (c : ℝ) : Family E (N+1) where
  val x r := ∫ s in c..r, F.val x s
  cont := intervalIntegral.continuous_parametric_primitive_of_continuous F.cont
  diff x := primitive_diff (F.diff x) c
  add x y r := by
    simp_rw [F.add]
    exact intervalIntegral.integral_add ((F.diff x).continuous.intervalIntegrable _ _)
      ((F.diff y).continuous.intervalIntegrable _ _)
  scale t x r := by simp_rw [F.scale]; rw [intervalIntegral.integral_const_mul]

def Family.weight (F : Family E N) (w : ℝ → ℝ) (hw : ContDiff ℝ N w) : Family E N where
  val x r := w r * F.val x r
  cont := (hw.continuous.comp continuous_snd).mul F.cont
  diff x := hw.mul (F.diff x)
  add x y r := by rw [F.add,mul_add]
  scale t x r := by rw [F.scale,mul_left_comm]

def Family.reparam (F : Family E N) (g : ℝ → ℝ) (hg : ContDiff ℝ N g) : Family E N where
  val x r := F.val x (g r)
  cont := F.cont.comp (continuous_fst.prodMk (hg.continuous.comp continuous_snd))
  diff x := (F.diff x).comp hg
  add x y r := F.add x y (g r)
  scale t x r := F.scale t x (g r)

end Dust.Spectral
