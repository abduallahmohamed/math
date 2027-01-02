import Ring.HReciprocal
import Ring.ShiftExpansion
noncomputable section
open Filter Topology
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 900000

variable {r : ℝ} (χ : ShiftCut r)

def hB (w : Space) (j l : Index) : HVal :=
  hConst (basis j l) - wSpatial w l • hMul (hPure (cutFirst χ j)) (hRecip (hSlope χ w))

def hBD (w : Space) (k j l : Index) : HVal :=
  let A := hSlope χ w
  let R := hRecip A;
  -(wSpatial w l • hMul
    (hMul (hPure (cutSecond χ k j)) (hConst 1 + A) -
     hMul (hPure (cutFirst χ j)) (hSlopeD χ w k)) (hMul R R))

theorem h_shift_read :
    ∀ᶠ w in 𝓝 (0:Space), (∀ x, 1 + fderiv ℝ χ.val x w ≠ 0) ∧
      (∀ j l x, hRead x (hB χ w j l) = (shiftB χ w j l x : ℂ)) ∧
      ∀ k j l x, hRead x (hBD χ w k j l) = (partialD k (shiftB χ w j l) x : ℂ) := by
  have ht : Tendsto (hSlope χ) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (hSlope χ) := by unfold hSlope; fun_prop
    simpa [hSlope] using hc.tendsto 0
  filter_upwards [ht.eventually h_recip_near,shift_denominator χ] with w hw hn
  refine ⟨hn,?_,?_⟩
  · intro j l x
    simp only [hB,map_sub,map_smul,hRead_const,hRead_mul,h_cut_first,hw.2,h_slope_read,
      Complex.real_smul,shiftB,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_inv,
      Complex.ofReal_add,Complex.ofReal_one,div_eq_mul_inv]
    ring
  intro k j l x
  have hD : hRead x (hSlopeD χ w k) =
      ((∑ m, wSpatial w m * partialD k (partialD m χ.val) x : ℝ) : ℂ) := by
    rw [Fin.sum_univ_succ]
    simp only [wSpatial_zero,wSpatial_succ,zero_mul,zero_add,hSlopeD,map_sum,map_smul,
      h_cut_second,Complex.real_smul,Complex.ofReal_sum,Complex.ofReal_mul]
  rw [shiftB_partial χ w hn]
  simp only [hBD,map_neg (hRead x),map_smul (hRead x),map_sub (hRead x),map_add (hRead x),hRead_mul,hRead_const,h_cut_second,
    h_cut_first,hD,hw.2,h_slope_read,Complex.real_smul,Complex.ofReal_neg,
    Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_add,Complex.ofReal_sub,
    Complex.ofReal_one,Complex.ofReal_pow,div_eq_mul_inv,← inv_pow]
  ring

end Dust.Spectral.Spatial
