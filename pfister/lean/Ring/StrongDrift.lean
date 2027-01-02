import Ring.SobolevAlgebra
import Ring.ChartOperator

noncomputable section
open MeasureTheory Dust.Finite
namespace Dust.Spectral
variable {r : ℝ} {u : XY → XY} {ε : ℝ}
set_option maxHeartbeats 800000

theorem zero_rep (x : Coeff) : represent 0 x = (x : Field) :=
  (represented 0 x _).mpr (by simp)

theorem lower_ae {t : ℝ} (ht : 1 < t) (x : Pair) :
    ((inclusion (show 0 ≤ t by linarith) x).1 : Plane → ℂ) =ᵐ[volume]
      (sobolevEmbed ht x.1 : Plane → ℂ) := by
  apply sobolevEmbed_ae
  rw [← zero_rep]
  exact (congrArg Prod.fst (inclusion_spec (show 0 ≤ t by linarith) x)).symm

def down (r : ℝ) := inclusion (show r-1 ≤ r by linarith)

def strongDrift (hr : 1 < r-1) (a : Coeff) : Op :=
  ((strongMul hr a).comp (first.comp (down r))).prod 0

theorem strongDrift_bound (hr : 1 < r-1) (a : Coeff) :
    ‖strongDrift hr a‖ ≤ ‖strongMul hr‖ * ‖a‖ * ‖down r‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  change ‖(strongMul hr a (down r x).1,(0 : Coeff))‖ ≤ _
  rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _),mul_assoc _ ‖down r‖]
  exact ((strongMul hr a).le_opNorm _).trans
    (mul_le_mul (strongMul_bound hr a) ((norm_fst_le _).trans ((down r).le_opNorm x))
      (norm_nonneg _) (by positivity))

theorem strongDrift_spec (hr : 1 < r-1) (a : Coeff)
    (ha : ∀ p, sobolevEmbed hr a p = (driftCoeff u ε (xy p) : ℂ))
    {D : Op} (hd : DriftActs u ε D) (x : Pair) :
    realize (r-1) (strongDrift hr a x) =
      realize 0 (D (inclusion (show 0 ≤ r by linarith) x)) := by
  let v := inclusion (show 0 ≤ r by linarith) x
  have hv : represent (r-1) (down r x).1 = (v.1 : Field) := by
    rw [← zero_rep]
    exact congrArg Prod.fst ((inclusion_spec (show r-1 ≤ r by linarith) x).trans (inclusion_spec (show 0 ≤ r by linarith) x).symm)
  rw [← inclusion_spec (show 0 ≤ r-1 by linarith)]
  apply congrArg (realize 0)
  apply Prod.ext
  · apply Lp.ext
    filter_upwards [lower_ae hr (strongDrift hr a x),sobolevEmbed_ae hr _ _ hv,(hd v).1]
      with p hp hq he
    change _ = (D v).1 p
    rw [hp,he,hq]
    change sobolevEmbed hr (strongMul hr a (down r x).1) p = _
    rw [strongMul_apply,ha,Complex.real_smul]
  · change _ = (D v).2
    rw [(hd v).2]
    apply represent_injective 0
    have e := congrArg Prod.snd (inclusion_spec (show 0 ≤ r-1 by linarith) (strongDrift hr a x))
    change represent 0 (inclusion (show 0 ≤ r-1 by linarith) (strongDrift hr a x)).2 = represent (r-1) 0 at e
    rw [map_zero] at e
    exact e.trans (map_zero _).symm

end Dust.Spectral
