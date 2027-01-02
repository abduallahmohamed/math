import Ring.BaselineChart
import Ring.Field

noncomputable section
open Dust.Finite Dust.Clock Real Set
namespace Dust.Spectral

def cylR (x : Space) : ℝ := √(x 0 ^ 2 + x 1 ^ 2)
def sectionAt (ε : ℝ) (x : Space) : XY := ((cylR x - 1)/ε, x 2/ε)
def revolve (ε : ℝ) (F : XY → XY) (x : Space) : Space :=
  let p := F (sectionAt ε x)
  let s := (1 + ε * p.1) / cylR x
  ![s * x 0, s * x 1, ε * p.2]

lemma revolve_fixed {ε : ℝ} (he : 0 < ε) {F : XY → XY} {x : Space}
    (hf : F (sectionAt ε x) = sectionAt ε x) : revolve ε F x = x := by
  have h : 1 + ε * (sectionAt ε x).1 = cylR x := by
    change 1 + ε * ((cylR x - 1)/ε) = _
    field_simp
    ring
  have hz : ε * (sectionAt ε x).2 = x 2 := mul_div_cancel₀ _ he.ne'
  unfold revolve
  rw [hf]
  by_cases hx : cylR x = 0
  · have hs := sq_sqrt (show 0 ≤ x 0 ^ 2 + x 1 ^ 2 by positivity)
    change cylR x ^ 2 = _ at hs
    have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 1)]
    have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0)]
    ext i
    fin_cases i <;> simp [hz,h0,h1]
  · dsimp only
    rw [h, div_self hx,hz]
    ext i
    fin_cases i <;> simp

end Dust.Spectral
