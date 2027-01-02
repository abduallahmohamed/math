import Ring.VacuumCertificate
import Ring.RootShifts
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

def MatterShifts {a b : ℝ} (k : 1 < s) (i : 1 < a) (j : 1 < b)
    (l : b ≤ a) (m : a ≤ s) (ε : ℝ) (Y : XY → XY) (z : StateAt k)
    (B : ℝ × StateAt k → Metric) (N : StateMap i) (P : StateMap j) : Prop :=
  ∃ (r : ℝ) (L : ScalarOp) (χ : ShiftCut r), 0 < r ∧ LapRecovery r L ∧
  (∀ x, 1 ≤ radial x → χ.val x = 0) ∧
  ∀ᶠ y in 𝓝 ((0:ℝ),z), 0 < y.1 → RepresentsMotion k ε Y z B y 0 →
    let W := stateChart k Y z y
    let H := poissonMetric (B y)
    let G := kickForce y.1 ε y.2.2 W H 0
    (SmoothState k y.2 → ∀ x,
      ShiftEquation χ L (fun d : Index × Index => fun q => H q d.1 d.2) x) ∧
    (∀ U, ExtendedMotion k (vectorValue k (positionPart k y.2)) U →
      ForceCommutator i j (stateOutput j P (stateProjection k j (l.trans m) y)) U G ∧
      ForceCommutator k i (stateOutput i N (stateProjection k i m y)) U G)


theorem matter_shifts_reduce {a b : ℝ} {i : 1 < a} {j : 1 < b}
    {l : b ≤ a} {m : a ≤ s} {N : StateMap i} {P : StateMap j}
    (ha : 3/2 < s-4)
    (h : SolvedTube hs 8 ε ((0:ℝ),z) (stateChart k Y z) Prod.fst (fun y => y.2.2) v φ) :
    let B := fun q => branchMetric hs 8 (v q) (φ q)
    MatterShifts k i j l m ε Y z B N P → RootShifts k i j l m ε Y z B N P := by
  intro B hM
  obtain ⟨r,L,χ,hr,hL,hχ,hm⟩ := hM
  refine ⟨r,L,χ,hr,hL,?_⟩
  filter_upwards [hm,h.vacuum_shift L ha continuousAt_fst (inner_vacuum_model hχ)]
    with y hy hv
  intro hd hz
  obtain ⟨hs',hf⟩ := hy hd hz
  exact ⟨fun x hx => hx.elim (fun h' => hs' h' x) (hv x),hf⟩

end Dust.Spectral.Spatial
