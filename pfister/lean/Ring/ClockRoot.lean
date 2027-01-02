import Ring.RelMotion
noncomputable section
open Filter Topology
open scoped ContDiff
namespace Dust.RelMotion

def clockSquare (δ L A C D : ℝ) := (C + δ^2*L^2)/(δ^2*D^2-A*C)
def clockFactor (δ L A C D : ℝ) := Real.sqrt (clockSquare δ L A C D)
def angularRate (δ L A C D : ℝ) := (L / clockFactor δ L A C D - D)/C

def ClockLaw (δ L A C D γ b : ℝ) : Prop :=
  0 < γ ∧ γ^2 * (A + 2*δ^2*b*D + δ^2*b^2*C) = -1 ∧ γ * (D + b*C) = L

variable {δ L A C D γ b : ℝ}

lemma clock_den_pos (ha : A < 0) (hc : 0 < C) (δ D : ℝ) : 0 < δ^2*D^2-A*C :=
  sub_pos.mpr (lt_of_lt_of_le (mul_neg_of_neg_of_pos ha hc) (by positivity))

lemma clock_sq_pos (ha : A < 0) (hc : 0 < C) (δ L D : ℝ) : 0 < clockSquare δ L A C D :=
  div_pos (by positivity) (clock_den_pos ha hc δ D)

lemma clock_pos (ha : A < 0) (hc : 0 < C) (δ L D : ℝ) : 0 < clockFactor δ L A C D :=
  Real.sqrt_pos.mpr (clock_sq_pos ha hc δ L D)

lemma clock_identity (hj : γ * (D + b*C) = L) :
    γ^2 * (A + 2*δ^2*b*D + δ^2*b^2*C) * C =
      δ^2*L^2 - γ^2 * (δ^2*D^2-A*C) := by
  rw [← hj]
  ring

theorem clock_solution (ha : A < 0) (hc : 0 < C) (δ L D : ℝ) :
    ClockLaw δ L A C D (clockFactor δ L A C D) (angularRate δ L A C D) := by
  have hp := clock_pos ha hc δ L D
  have hj : clockFactor δ L A C D * (D + angularRate δ L A C D * C) = L := by
    rw [angularRate,div_mul_cancel₀ _ hc.ne',add_sub_cancel,mul_div_cancel₀ _ hp.ne']
  refine ⟨hp,?_,hj⟩
  apply mul_right_cancel₀ hc.ne'
  rw [clock_identity hj,clockFactor,Real.sq_sqrt (clock_sq_pos ha hc δ L D).le,
    clockSquare,div_mul_cancel₀ _ (clock_den_pos ha hc δ D).ne']
  ring

theorem ClockLaw.unique (h : ClockLaw δ L A C D γ b) (ha : A < 0) (hc : 0 < C) :
    γ = clockFactor δ L A C D ∧ b = angularRate δ L A C D := by
  obtain ⟨hp,hu,hj⟩ := h
  have he := clock_identity (δ:=δ) (A:=A) hj
  rw [hu] at he
  have hs : γ^2 = clockSquare δ L A C D := by
    rw [clockSquare,eq_div_iff (clock_den_pos ha hc δ D).ne']
    linarith
  have hg : γ = clockFactor δ L A C D := by
    rw [clockFactor,← hs,Real.sqrt_sq hp.le]
  refine ⟨hg,?_⟩
  rw [angularRate,← hg,eq_div_iff hc.ne',eq_sub_iff_add_eq,eq_div_iff hp.ne']
  rw [← hj]
  ring

theorem clock_flat (L : ℝ) (hc : 0 < C) :
    clockFactor 0 L (-1) C 0 = 1 ∧ angularRate 0 L (-1) C 0 = L/C := by
  simp [clockFactor,clockSquare,angularRate,hc.ne']
end Dust.RelMotion
