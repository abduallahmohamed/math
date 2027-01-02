import Ring.SpatialMinor
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 1400000

variable {s : ℝ}

def linearPart (s : ℝ) (u : Vec) (i j : Fin 3) :=
  diff s i (u j) - if j = i then ∑ k, diff s k (u k) else 0

def correction (hs : 3/2 < s-1) (u : Vec) : Mat :=
  fun i j => linearPart s u i j - minor hs (u (i+1)) (u (i+2)) (j+1) (j+2)

theorem linear_div (s : ℝ) (u : Vec) (i : Fin 3) :
    div3 (fields (s-1) (linearPart s u i)) = 0 := by
  unfold div3 fields linearPart
  simp only [map_sub,map_sum,apply_ite (represent (s-1)),map_zero,diff_spec]
  fin_cases i <;>
    simp [D,Fin.sum_univ_three,sub_eq_add_neg,lineDerivOp_add,lineDerivOp_neg,
      commute 0 1,commute 0 2,commute 1 2] <;> abel

theorem correction_solenoidal (hs : 3/2 < s-1) (u : Vec) :
    Solenoidal s (correction hs u) := by
  intro i
  have h := linear_div s u i
  have g := minor_div hs (u (i+1)) (u (i+2))
  unfold div3 fields at h ⊢
  rw [Fin.sum_univ_three] at h ⊢
  unfold correction
  simp only [map_sub]
  refine Eq.trans ?_ ((congrArg₂ (· - ·) h g).trans (sub_zero 0))
  have sub (j : Fin 3) (a b : Field) : D j (a - b) = D j a - D j b :=
    map_sub (lineDerivOpCLM ℝ Field (axes j)) a b
  rw [sub,sub,sub,sub_add_sub_comm,sub_add_sub_comm]
  rfl

theorem correction_smooth (hs : 3/2 < s-1) : ContDiff ℝ ∞ (correction hs) := by
  unfold correction linearPart minor
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  split <;> fun_prop

theorem correction_zero (hs : 3/2 < s-1) : correction hs 0 = 0 := by
  ext i j
  simp [correction,linearPart,minor]

end Dust.Spectral.Spatial
