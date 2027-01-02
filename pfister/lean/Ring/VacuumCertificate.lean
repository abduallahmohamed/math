import Ring.HModels
import Ring.HOpRead
import Ring.HOpSmooth
import Ring.VacuumTube
noncomputable section
open Dust.Finite Filter Topology
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 1100000


theorem inner_vacuum_model {r : ℝ} {χ : ShiftCut r}
    (hχ : ∀ x, 1 ≤ radial x → χ.val x = 0) : VacuumModel χ := by
  obtain ⟨c,hc,ho⟩ := inner_cut_coeff
  exact h_models hχ hc ho (h_rhs_read χ) (h_op_smooth χ c)

theorem vacuum_operators :
    ∃ r : ℝ, 0 < r ∧ ∃ (L : ScalarOp) (χ : ShiftCut r),
      LapRecovery r L ∧ (∀ x, 1 ≤ radial x → χ.val x = 0) ∧ VacuumModel χ := by
  obtain ⟨r,hr,L,hL⟩ := local_lap_inverse
  obtain ⟨χ,hχ⟩ := inner_cut hr
  exact ⟨r,hr,L,χ,hL,hχ,inner_vacuum_model hχ⟩

variable {s ε r : ℝ} {hs : 3/2 < s-1} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {W : E → XY → XY}
    {δ τ : E → ℝ} {v : E → Motion hs} {φ : E → SourceArray hs r}

theorem SolvedTube.vacuum
    (h : SolvedTube hs r ε x W δ τ v φ) (ha : 3/2 < s-4)
    (hd : Tendsto δ (𝓝 x) (𝓝 0)) :
    ∀ᶠ y in 𝓝 x, VacuumRegular (δ y) ε (τ y) (W y) (physicalBranch hs r (v y) (φ y)) := by
  obtain ⟨_,_,_,_,hL,_,hm⟩ := vacuum_operators
  exact h.vacuum_regular hL ha hd hm

end Dust.Spectral.Spatial
