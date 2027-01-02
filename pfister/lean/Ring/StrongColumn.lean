import Ring.ColumnRule
import Ring.StrongDrift

noncomputable section
open MeasureTheory TemperedDistribution LineDeriv
namespace Dust.Spectral
set_option maxHeartbeats 1000000
variable {r : ℝ}

theorem partial_exists (r : ℝ) (v : Plane) :
    ∃ T : ScalarOp, ∀ x, represent (r-1) (T x) = ∂_{v} (represent r x) := by
  apply graph_lift (represent (r-1)) (represent_injective _)
    ((lineDerivOpCLM ℝ Field v).comp (represent r))
  intro x
  have h : MemSobolev r 2 (represent r x) := ⟨x,(represented r x _).mp rfl⟩
  obtain ⟨z,hz⟩ := h.lineDerivOp (m := v)
  exact ⟨z,(represented (r-1) z _).mpr hz⟩

def partialOp (r : ℝ) (i : Fin 2) := (partial_exists r (axes i)).choose

def columnOp (hr : 1 < r-1) (a b : Coeff) : ScalarOp :=
  (strongMul hr a).comp (partialOp r 0) + (strongMul hr b).comp (partialOp r 1)

theorem column_bound (hr : 1 < r-1) (a b : Coeff) :
    ‖columnOp hr a b‖ ≤ ‖strongMul hr‖ * ‖a‖ * ‖partialOp r 0‖ +
      ‖strongMul hr‖ * ‖b‖ * ‖partialOp r 1‖ := by
  apply (norm_add_le _ _).trans
  exact add_le_add (((strongMul hr a).opNorm_comp_le _).trans
    (mul_le_mul_of_nonneg_right (strongMul_bound hr a) (norm_nonneg _)))
    (((strongMul hr b).opNorm_comp_le _).trans
    (mul_le_mul_of_nonneg_right (strongMul_bound hr b) (norm_nonneg _)))

def Solenoidal (s : ℝ) (a b : Coeff) := divergence (represent s a) (represent s b) = 0

theorem column_spec (hr : 1 < r-1) (a b u f : Coeff)
    (hd : Solenoidal (r-1) a b) (hu : represent (r-1) u = represent r f) :
    divergence (represent (r-1) (strongMul hr a u)) (represent (r-1) (strongMul hr b u)) =
      represent (r-1) (columnOp hr a b f) := by
  apply column_rule hr (axes 0) (axes 1) a b u (partialOp r 0 f) (partialOp r 1 f) hd
  · rw [hu]; exact ((partial_exists r (axes 0)).choose_spec f).symm
  · rw [hu]; exact ((partial_exists r (axes 1)).choose_spec f).symm

theorem rotated_solenoidal (r : ℝ) (u : Coeff) :
    Solenoidal (r-1) (partialOp r 1 u) (-partialOp r 0 u) := by
  unfold Solenoidal divergence dx dy partialOp
  rw [map_neg,(partial_exists r (axes 1)).choose_spec,(partial_exists r (axes 0)).choose_spec,
    mixed, lineDerivOp_neg,add_neg_cancel]

end Dust.Spectral
