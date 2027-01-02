import Ring.FreeTranslations
import Ring.TwoForces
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

def FreeEstimates {a b : ℝ} (bs : 1 < s-1) (ba : 1 < a-1) (bb : 1 < b-1)
    (k : 1 < s) (i : 1 < a) (j : 1 < b)
    (l : b ≤ a) (m : a ≤ s) (ε : ℝ) (Y : XY → XY) (z : StateAt k)
    (B : ℝ × StateAt k → Metric) (N : StateMap i) (P : StateMap j) : Prop :=
  ∀ᶠ y in 𝓝 ((0:ℝ),z), 0 < y.1 → RepresentsMotion k ε Y z B y 0 →
    let W := stateChart k Y z y
    let H := poissonMetric (B y)
    let G := kickForce y.1 ε y.2.2 W H 0
    (∀ U, ExtendedMotion k (vectorValue k (positionPart k y.2)) U →
      FreeForce ba bb l (stateOutput j P (stateProjection k j (l.trans m) y)) U G ∧
      FreeForce bs ba m (stateOutput i N (stateProjection k i m y)) U G)




theorem free_estimates_reduce {a b : ℝ} {i : 1 < a} {j : 1 < b}
    {l : b ≤ a} {m : a ≤ s} {N : StateMap i} {P : StateMap j}
    {bs : 1 < s-1} {ba : 1 < a-1} {bb : 1 < b-1}
    (hab : a = b+1) (hsa : s = a+1) (hb : 3 < b) {B : ℝ × StateAt k → Metric}
    (hf : FreeEstimates bs ba bb k i j l m ε Y z B N P) :
    TwoForces k i j l m ε Y z B N P := by
  filter_upwards [hf] with y hy
  intro hd hz W H G U hu
  obtain ⟨h₁,h₂⟩ := hy hd hz U hu
  let u := positionPart k y.2
  have he : EqOn U (vectorValue i (lowerVector k i m u)) (closedRegion 2) :=
    fun x hx => (hu.1 hx).trans (lowerVector_value k i m u hx).symm
  exact ForceLevels.both (free_translations ba bb l hab hb _ he h₁)
    (free_translations bs ba m hsa (by linarith) u hu.1 h₂)

end Dust.Spectral.Spatial
