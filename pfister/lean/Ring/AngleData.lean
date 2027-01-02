import Ring.Thin
open Real Set
noncomputable section
namespace Dust.Finite

abbrev Angular := ℝ × ℝ × ℝ × ℝ
def angleBox : Set Angular := {q | q.1 ∈ Icc 0 (1/24) ∧ q.2.1 ∈ Icc 0 1 ∧
  q.2.2.1 ∈ Icc 0 4 ∧ q.2.2.2 ∈ Icc 0 2 ∧ 1 ≤ q.2.1^2 + q.2.2.1}
def shrink (t : ℝ) := (√(1+t^2))⁻¹
def angleData (e t : ℝ) : Angular :=
  (e, shrink t, scaledChord e t * (shrink t)^2, e * scaledChord e t * shrink t)
abbrev SpacePair := ℝ × ℝ × ℝ
def angleDen (q : Angular) (p : SpacePair) :=
  q.2.1^2 * (p.2.1^2 + p.2.2^2) +
    4*(1+q.1*p.1)*(1+q.1*p.1+q.1*p.2.1)*q.2.2.1
def angleKernel (a b : ℝ) (q : Angular) (p : SpacePair) :=
  π*(a*(q.2.1*p.2.1+2*(1+q.1*p.1)*q.2.2.2)+b*q.2.1*p.2.2) /
    (angleDen q p * √(angleDen q p))
def away : Set SpacePair := {p | |p.1| < 10 ∧ |p.2.1| < 10 ∧ 0 < p.2.1^2+p.2.2^2}
end Dust.Finite
