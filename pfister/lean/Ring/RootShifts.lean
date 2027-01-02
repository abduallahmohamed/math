import Ring.BranchFour
import Ring.ForceRoot
import Ring.ShiftEquation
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

def RootShifts {a b : ℝ} (k : 1 < s) (i : 1 < a) (j : 1 < b)
    (l : b ≤ a) (m : a ≤ s) (ε : ℝ) (Y : XY → XY) (z : StateAt k)
    (B : ℝ × StateAt k → Metric) (N : StateMap i) (P : StateMap j) : Prop :=
  ∃ (r : ℝ) (L : ScalarOp) (χ : ShiftCut r), 0 < r ∧ LapRecovery r L ∧
  ∀ᶠ y in 𝓝 ((0:ℝ),z), 0 < y.1 → RepresentsMotion k ε Y z B y 0 →
    let W := stateChart k Y z y
    let H := poissonMetric (B y)
    let G := kickForce y.1 ε y.2.2 W H 0
    (∀ x, (SmoothState k y.2 ∨ (∀ᶠ q in 𝓝 x, spatialMatterRhs y.1 ε y.2.2 W H q = 0)) →
      ShiftEquation χ L (fun d : Index × Index => fun q => H q d.1 d.2) x) ∧
    (∀ U, ExtendedMotion k (vectorValue k (positionPart k y.2)) U →
      ForceCommutator i j (stateOutput j P (stateProjection k j (l.trans m) y)) U G ∧
      ForceCommutator k i (stateOutput i N (stateProjection k i m y)) U G)

theorem root_shifts_reduce {a b : ℝ} {i : 1 < a} {j : 1 < b}
    {l : b ≤ a} {m : a ≤ s} {N : StateMap i} {P : StateMap j}
    (ha : 3/2 < s-4) (hb : 3 < b) (hab : a = b+1) (hsa : s = a+1)
    (heq : EqOn Y (vectorValue k (positionPart k z)) (closedRegion 2))
    (h : SolvedTube hs 8 ε ((0:ℝ),z) (stateChart k Y z) Prod.fst (fun y => y.2.2) v φ) :
    let B := fun q => branchMetric hs 8 (v q) (φ q)
    RootShifts k i j l m ε Y z B N P → FieldEstimates k i j l m ε Y z B N P := by
  intro B hR
  obtain ⟨r,L,χ,_,hL,hr⟩ := hR
  have ht : Tendsto v (𝓝 ((0:ℝ),z)) (𝓝 0) := h.motion.2.1 ▸ h.motion.1.continuousAt.tendsto
  filter_upwards [hr,ht.eventually (branch_four hs ha 8)] with y hy hf
  intro hd hz
  obtain ⟨hS,hF⟩ := hy hd hz
  let f := fun d : Index × Index => fun q => poissonMetric (B y) q d.1 d.2
  have h4 (d) : ContDiff ℝ 4 (f d) := hf (φ y) d.1 d.2
  refine ⟨?_,?_,?_⟩
  · intro x hx
    filter_upwards [hx.eventually_nhds] with q hq
    intro u w
    exact shift_equation_regular hL h4 (hS q (.inr hq)) (u,w)
  · intro U hu
    obtain ⟨hp,hn⟩ := hF U hu
    have h0 := force_root heq hz hu
    exact ⟨lap_output_of_force_commutator l hab hb h0 hp,
      lap_output_of_force_commutator m hsa (by linarith) h0 hn⟩
  · intro hs' u w
    exact contDiff_iff_contDiffAt.mpr fun q =>
      shift_equation_regular hL h4 (hS q (.inl hs')) (u,w)

end Dust.Spectral.Spatial
