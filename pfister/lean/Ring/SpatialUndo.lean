import Ring.SpatialCanonical
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 1400000

open Dust.Bootstrap Filter Topology
variable {s : ℝ}

def jacOp (hs : 3/2 < s-1) (u : Vec) := -strongMul hs (jacChange hs u)

theorem jacOp_smooth (hs : 3/2 < s-1) : ContDiff ℝ ∞ (jacOp hs) := by
  have := correction_smooth hs
  unfold jacOp jacChange
  simp only [Fin.sum_univ_three]
  fun_prop

theorem jacOp_zero (hs : 3/2 < s-1) : jacOp hs 0 = 0 := by
  simp [jacOp,jacChange,correction_zero]

def undoRow (hs : 3/2 < s-1) (j : Fin 3) (z : Vec × Coeff) :=
  solve (jacOp hs z.1) (diff s j z.2 -
    ∑ k : Fin 3, strongMul hs (diff s k z.2) (correction hs z.1 j k))

theorem undoRow_smooth (hs : 3/2 < s-1) (j : Fin 3) (x : Coeff) :
    ContDiffAt ℝ ∞ (undoRow hs j) (0,x) := by
  have := correction_smooth hs
  have := jacOp_smooth hs
  unfold undoRow
  apply solve_contDiffAt
  · fun_prop
  · simp only [Fin.sum_univ_three]
    fun_prop
  · simp [jacOp_zero]

theorem undoRow_spec (hs : 3/2 < s-1) :
    ∀ᶠ u in 𝓝 (0 : Vec), ∀ j x,
      pushSource hs u (undoRow hs j (u,x)) = diff s j x -
        ∑ k : Fin 3, strongMul hs (diff s k x) (correction hs u j k) := by
  have h : ∀ᶠ u in 𝓝 (0 : Vec), ‖jacOp hs u‖ < 1 :=
    (isOpen_lt (jacOp_smooth hs).continuous.norm continuous_const).mem_nhds (by simp [jacOp_zero])
  filter_upwards [h] with u hu
  intro j x
  have e := solve_eq hu (diff s j x -
    ∑ k : Fin 3, strongMul hs (diff s k x) (correction hs u j k))
  simpa only [add_apply,one_apply_eq_self,jacOp,sub_neg_eq_add,
    pushSource,undoRow] using e

end Dust.Spectral.Spatial
