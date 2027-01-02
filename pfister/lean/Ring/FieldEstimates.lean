import Ring.VacuumOrbit
import Ring.RootBootstrap
import Ring.CollarClock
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

def FieldEstimates {a b : ℝ} (k : 1 < s) (i : 1 < a) (j : 1 < b)
    (l : b ≤ a) (m : a ≤ s) (ε : ℝ) (Y : XY → XY) (z : StateAt k)
    (B : ℝ × StateAt k → Metric) (N : StateMap i) (P : StateMap j) : Prop :=
  ∀ᶠ y in 𝓝 ((0:ℝ),z), 0 < y.1 → RepresentsMotion k ε Y z B y 0 →
    VacuumRegular y.1 ε y.2.2 (stateChart k Y z y) (poissonMetric (B y)) ∧
    (∀ U, ExtendedMotion k (vectorValue k (positionPart k y.2)) U →
      LapOutput i j l (stateOutput j P (stateProjection k j (l.trans m) y)) U ∧
      LapOutput k i m (stateOutput i N (stateProjection k i m y)) U) ∧
    (SmoothState k y.2 → ∀ r t, ContDiff ℝ ∞ (fun x => poissonMetric (B y) x r t))


theorem estimate_reduction (k : 1 < s) (hs : 3/2 < s-1) (ha : 1 < s-4) (hn : ∃ n : ℕ, s = n) :
    ∃ T ∈ 𝓝 (0 : StateAt k), ∀ z ∈ T, ∀ ε ∈ Ioc (0:ℝ) (1/24), ∀ Y : XY → XY,
      BaselineChart Y → ChartMirror Y → 0 < z.2 →
      EqOn Y (vectorValue k (positionPart k z)) (closedRegion 2) →
      ∀ v φ, SolvedTube hs 8 ε ((0:ℝ),z) (stateChart k Y z) Prod.fst (fun y => y.2.2) v φ →
      ∀ {a b : ℝ} {i : 1 < a} {j : 1 < b} {l : b ≤ a} {m : a ≤ s} {N : StateMap i} {P : StateMap j},
        let B := fun q => branchMetric hs 8 (v q) (φ q)
        FieldEstimates k i j l m ε Y z B N P → RootEstimates k i j l m ε Y z B N P := by
  obtain ⟨T,hT,hc⟩ := positive_collar k hs ha hn
  refine ⟨T,hT,?_⟩
  intro z hz ε he Y hy hm hp heq v φ h a b i j l m N P B hE
  have ha' : 1 < s-2 := by linarith
  filter_upwards [hE,h.labels,h.collar_clock he hy hp ha' hn heq,
    hc z hz ε he Y hy hm hp heq v φ h] with y he' hl hcl hcol
  intro hd hr
  obtain ⟨hv,ho,hg⟩ := he' hd hr
  have hw : ContDiff ℝ 2 (stateChart k Y z y) := by
    simpa only [deform,id_eq,add_sub_cancel_left] using (state_deform_c2 ha' hy z y).sub contDiff_id
  obtain ⟨U,hU⟩ := hcol hr (vacuum_orbit he ⟨hl.1,hl.2.1⟩ hw hcl hv)
  exact ⟨⟨U,hU,ho U hU⟩,hg⟩

end Dust.Spectral.Spatial
