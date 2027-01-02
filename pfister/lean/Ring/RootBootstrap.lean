import Ring.LapRegularity
import Ring.StateCertificate
noncomputable section
open Dust.Finite Dust.Clock MeasureTheory Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 430000
variable {s ε : ℝ} {Y : XY → XY}

set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

def RootEstimates {a b : ℝ} (k : 1 < s) (i : 1 < a) (j : 1 < b)
    (l : b ≤ a) (m : a ≤ s) (ε : ℝ) (Y : XY → XY) (z : StateAt k)
    (B : ℝ × StateAt k → Metric) (N : StateMap i) (P : StateMap j) : Prop :=
  ∀ᶠ y in 𝓝 ((0:ℝ),z), 0 < y.1 → RepresentsMotion k ε Y z B y 0 →
    (∃ U, ExtendedMotion k (vectorValue k (positionPart k y.2)) U ∧
      LapOutput i j l (stateOutput j P (stateProjection k j (l.trans m) y)) U ∧
      LapOutput k i m (stateOutput i N (stateProjection k i m y)) U) ∧
    (SmoothState k y.2 → ∀ r t, ContDiff ℝ ∞ (fun x => poissonMetric (B y) x r t))

theorem root_bootstrap {a b : ℝ} {k : 1 < s} {i : 1 < a} {j : 1 < b}
    {l : b ≤ a} {m : a ≤ s} (hs : 1 < s-2) (hb : 1 < b-2) (hr : s = b+2)
    {z : StateAt k} {B : ℝ × StateAt k → Metric} {N : StateMap i} {P : StateMap j}
    (hg : ∀ᶠ y in 𝓝 ((0:ℝ),z),
      InverseGain k i m (stateOutput i N (stateProjection k i m y)) ∧
      InverseGain i j l (stateOutput j P (stateProjection k j (l.trans m) y)))
    (he : RootEstimates k i j l m ε Y z B N P) : RootRegularity k ε z Y B := by
  filter_upwards [hg,he] with y hgy hey
  intro hp hz
  obtain ⟨⟨U,hU,hD,hE⟩,hmetric⟩ := hey hp hz
  have hw := lap_regularity hs hb hr hgy.2 hgy.1 (w := y.2) hU hD hE
  exact ⟨hw,hmetric hw⟩

end Dust.Spectral.Spatial
