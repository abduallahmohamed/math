import Ring.HVal
import Ring.CutJet
import Ring.Bootstrap
noncomputable section
open Filter Topology
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 900000

open Dust.Bootstrap

def hRecip (a : HVal) := solve (-hMul a) (hConst 1)

theorem h_recip_near :
    ∀ᶠ a in 𝓝 (0:HVal), ContDiffAt ℝ ∞ hRecip a ∧
      ∀ x, hRead x (hRecip a) = (1 + hRead x a)⁻¹ := by
  have hn : ∀ᶠ a in 𝓝 (0:HVal), ‖-hMul a‖ < 1 :=
    (isOpen_lt (hMul.continuous.neg.norm) continuous_const).mem_nhds (by simp)
  filter_upwards [hn] with a ha
  refine ⟨solve_contDiffAt hMul.contDiff.contDiffAt.neg contDiffAt_const ha,?_⟩
  intro x
  have he : hRecip a + hMul a (hRecip a) = hConst 1 := by
    simpa [hRecip] using solve_eq ha (hConst 1)
  have hr := congrArg (hRead x) he
  simp only [map_add,hRead_mul,hRead_const,Complex.ofReal_one] at hr
  exact eq_inv_of_mul_eq_one_left (by rw [mul_comm,add_mul,one_mul]; exact hr)

theorem h_read_rep {f : Space → ℝ} {a : Coeff} (ha : LocalRep 2 a f) (hf : Continuous f)
    (x : Space) : hRead x (hPure a) = (f x : ℂ) := by
  rw [hRead_pure,rep_value ha (by norm_num) hf]

variable {r : ℝ} (χ : ShiftCut r)

theorem h_cut_first (i : Index) (x : Space) :
    hRead x (hPure (cutFirst χ i)) = (partialD i χ.val x : ℂ) :=
  h_read_rep (cut_first_rep χ i) (cut_first_smooth χ i).continuous x

theorem h_cut_second (i j : Index) (x : Space) :
    hRead x (hPure (cutSecond χ i j)) = (partialD i (partialD j χ.val) x : ℂ) :=
  h_read_rep (cut_second_rep χ i j) (cut_second_smooth χ i j).continuous x

def hSlope (w : Space) : HVal :=
  ∑ k : Fin 3, w k • hPure (cutFirst χ k.succ)

def hSlopeD (w : Space) (i : Index) : HVal :=
  ∑ k : Fin 3, w k • hPure (cutSecond χ i k.succ)

theorem h_slope_read (w x : Space) :
    hRead x (hSlope χ w) = (fderiv ℝ χ.val x w : ℂ) := by
  rw [direction_spatial]
  simp only [hSlope,map_sum,map_smul,h_cut_first,Complex.real_smul,Complex.ofReal_sum,Complex.ofReal_mul]

end Dust.Spectral.Spatial
