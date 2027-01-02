import Ring.SpatialBase
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 1400000

abbrev Triple := Fin 3 → Field

def D (i : Fin 3) (f : Field) := ∂_{axes i} f

theorem commute (i j : Fin 3) (f : Field) :
    ∂_{axes i} (∂_{axes j} f) = ∂_{axes j} (∂_{axes i} f) := by
  simp_rw [lineDeriv_eq_fourierMultiplierCLM, map_smul]
  rw [fourierMultiplierCLM_fourierMultiplierCLM_apply (by fun_prop) (by fun_prop),
      fourierMultiplierCLM_fourierMultiplierCLM_apply (by fun_prop) (by fun_prop),
      mul_comm (G := Domain → ℂ)]

def div3 (f : Triple) := ∑ i, D i (f i)
def rot3 (f : Triple) (i j : Fin 3) := D j (f i) - D i (f j)
def forcing (i : Fin 3) (d : Field) (c : Triple) := D i d + ∑ j, D j (c j)

theorem div_rot (f : Triple) (i : Fin 3) :
    forcing i (div3 f) (rot3 f i) = Δ (f i) := by
  unfold forcing div3 rot3
  rw [laplacian_eq_sum axes]
  simp only [Fin.sum_univ_three,D,lineDerivOp_add,sub_eq_add_neg,lineDerivOp_neg]
  rw [commute i 0 (f 0),commute i 1 (f 1),commute i 2 (f 2)]
  abel

theorem forcing_regular {s : ℝ} (i : Fin 3) {d : Field} {c : Triple}
    (hd : MemSobolev (s-1) 2 d) (hc : ∀ j, MemSobolev (s-1) 2 (c j)) :
    MemSobolev (s-2) 2 (forcing i d c) := by
  rw [show s-2 = s-1-1 by ring,forcing,Fin.sum_univ_three]
  exact (hd.lineDerivOp (m := axes i)).add
    ((((hc 0).lineDerivOp (m := axes 0)).add ((hc 1).lineDerivOp (m := axes 1))).add
      ((hc 2).lineDerivOp (m := axes 2)))

theorem gain (n : ℕ) {f : Triple} (h : ∀ i, MemSobolev 0 2 (f i))
    (hd : MemSobolev ((n:ℝ)-1) 2 (div3 f))
    (hc : ∀ i j, MemSobolev ((n:ℝ)-1) 2 (rot3 f i j)) :
    ∀ i, MemSobolev (n:ℝ) 2 (f i) := by
  intro i
  apply elliptic_gain (h i)
  rw [← div_rot]
  exact forcing_regular i hd (hc i)

end Dust.Spectral.Spatial
