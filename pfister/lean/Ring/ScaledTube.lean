import Ring.Target
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section
open scoped ContDiff
namespace Dust

def scaledChart (ε : ℝ) (Y : Disk → Disk) (a : Disk) : Disk :=
  (![1,0] : Disk) + ε • Y a

lemma scaledChart_deriv (ε : ℝ) {Y : Disk → Disk} (h : ContDiff ℝ ∞ Y) (a : Disk) :
    fderiv ℝ (scaledChart ε Y) a = ε • fderiv ℝ Y a := by
  exact (((h.differentiable (by simp) a).hasFDerivAt.const_smul ε).const_add
    (![1,0] : Disk)).fderiv

structure TubeData where
  Y : Disk → Disk
  p : ℝ → ℝ
  ε : ℝ
  δ : ℝ
  B : ℝ
  he : 0 < ε
  hd : 0 < δ
  small : ε * B < 1
  bound : ∀ a, radiusSq a ≤ 1 → |Y a 0| ≤ B
  smooth : ContDiff ℝ ∞ Y
  inj : Set.InjOn Y {a | radiusSq a ≤ 1}
  regular : ∀ a, radiusSq a ≤ 1 → Function.Injective (fderiv ℝ Y a)
  positive : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 < p r

namespace TubeData
variable (d : TubeData)

def tube : Tube where
  X := scaledChart d.ε d.Y
  rate := fun r => d.δ * Real.sqrt (d.p r) / d.ε
  smooth := contDiff_const.add ((contDiff_const (c := d.ε)).smul d.smooth)
  injective := by
    intro a ha b hb hab
    exact d.inj ha hb (smul_right_injective Disk d.he.ne' (add_left_cancel hab))
  regular := by
    intro a ha u v huv
    rw [scaledChart_deriv _ d.smooth] at huv
    exact d.regular a ha (smul_right_injective Disk d.he.ne' huv)
  offAxis := by
    intro a ha
    change 0 < 1 + d.ε * d.Y a 0
    have hl := mul_le_mul_of_nonneg_left (abs_le.mp (d.bound a ha)).1 d.he.le
    linarith [d.small]
  forward := by
    intro a ha
    exact div_pos (mul_pos d.hd (Real.sqrt_pos.mpr (d.positive _ ⟨by
      unfold radiusSq
      positivity, ha⟩))) d.he

lemma tube_X : d.tube.X = scaledChart d.ε d.Y := rfl

lemma tube_rate (r : ℝ) : d.tube.rate r = d.δ * Real.sqrt (d.p r) / d.ε := rfl

lemma turn_image (a : Disk) :
    fderiv ℝ d.tube.X a (d.tube.turn a) =
      (d.δ * Real.sqrt (d.p (radiusSq a))) •
        (fderiv ℝ d.Y a (![-a 1, a 0] : Disk)) := by
  rw [tube_X, scaledChart_deriv _ d.smooth, Tube.turn, tube_rate,
    smul_apply, map_smul, smul_smul, mul_div_cancel₀ _ d.he.ne']

end TubeData
end Dust
#print axioms Dust.TubeData.turn_image
#print axioms Dust.TubeData.tube
