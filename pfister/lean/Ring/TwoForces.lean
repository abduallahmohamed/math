import Ring.SmoothShift
import Ring.MatterPositive
import Ring.MatterShifts
noncomputable section
open Dust.Finite Dust.Clock MeasureTheory Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 430000
variable {s ε : ℝ} {Y : XY → XY}

set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
variable {k : 1 < s} {z : StateAt k} {hs : 3/2 < s-1}
    {v : ℝ × StateAt k → Motion hs} {φ : ℝ × StateAt k → SourceArray hs 8}

def TwoForces {a b : ℝ} (k : 1 < s) (i : 1 < a) (j : 1 < b)
    (l : b ≤ a) (m : a ≤ s) (ε : ℝ) (Y : XY → XY) (z : StateAt k)
    (B : ℝ × StateAt k → Metric) (N : StateMap i) (P : StateMap j) : Prop :=
  ∀ᶠ y in 𝓝 ((0:ℝ),z), 0 < y.1 → RepresentsMotion k ε Y z B y 0 →
    let W := stateChart k Y z y
    let H := poissonMetric (B y)
    let G := kickForce y.1 ε y.2.2 W H 0
    (∀ U, ExtendedMotion k (vectorValue k (positionPart k y.2)) U →
      ForceCommutator i j (stateOutput j P (stateProjection k j (l.trans m) y)) U G ∧
      ForceCommutator k i (stateOutput i N (stateProjection k i m y)) U G)



theorem two_forces_reduce {a b : ℝ} {i : 1 < a} {j : 1 < b}
    {l : b ≤ a} {m : a ≤ s} {N : StateMap i} {P : StateMap j}
    (ha : 3/2 < s-4) (hn : ∃ n : ℕ, s = n)
    (he : ε ∈ Ioc (0:ℝ) (1/24)) (hy : BaselineChart Y) (hp : 0 < z.2)
    (heq : EqOn Y (vectorValue k (positionPart k z)) (closedRegion 2))
    (hm : ∀ᶠ y in 𝓝 ((0:ℝ),z), SmoothState k y.2 → SmoothMatch (stateChart k Y z y))
    (h : SolvedTube hs 8 ε ((0:ℝ),z) (stateChart k Y z) Prod.fst (fun y => y.2.2) v φ) :
    let B := fun q => branchMetric hs 8 (v q) (φ q)
    TwoForces k i j l m ε Y z B N P → MatterShifts k i j l m ε Y z B N P := by
  intro B hF
  obtain ⟨r,hr,L,χ,hL,hχ,_⟩ := vacuum_operators
  refine ⟨r,L,χ,hr,hL,hχ,?_⟩
  filter_upwards [hm,hF,h.smooth_shift L ha continuousAt_fst he hχ,
    h.matter_positive he hy hp (by linarith) hn heq] with y hZ hf hS hP
  intro hd hz
  exact ⟨fun h' => hS (hZ h') hP.1 hP.2,hf hd hz⟩

end Dust.Spectral.Spatial
