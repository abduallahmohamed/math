import Ring.SpatialRecover
import Ring.SpatialColumn
import Ring.Bootstrap
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 1400000

open Dust.Bootstrap
variable {s : ℝ} {n : ℕ}

def fields (s : ℝ) (v : Vec) : Triple := fun i => represent s (v i)

def includeVec (h : 0 ≤ s) : Vec →L[ℝ] Vec :=
  ContinuousLinearMap.pi fun i => (lower h).comp (.proj i)

theorem include_spec (h : 0 ≤ s) (u : Vec) (i : Fin 3) :
    represent 0 (includeVec h u i) = represent s (u i) :=
  lower_spec h (u i)

def Matches (s : ℝ) (a b : Data) : Prop :=
  represent (s-1) a.1 = represent (0-1) b.1 ∧
  ∀ i j, represent (s-1) (a.2 i j) = represent (0-1) (b.2 i j)

theorem high_compatible (h : 0 ≤ s) (n : ℕ) {a b : Data} (hab : Matches s a b) :
    includeVec h (high s n a) = high 0 n b := by
  funext i
  apply represent_injective 0
  rw [include_spec,high_spec,high_spec,hab.1]
  simp_rw [hab.2 i]

def Equation (v : Vec) (b : Data) : Prop :=
  represent (0-1) b.1 = div3 (fields 0 v) ∧
  ∀ i j, represent (0-1) (b.2 i j) = rot3 (fields 0 v) i j

theorem reconstruct_eq (h : 0 ≤ s) (hn : s ≤ 2*n) {v : Vec} {b : Data}
    (he : Equation v b) : includeVec h (low hn v) + high 0 n b = v := by
  funext i
  apply represent_injective 0
  rw [Pi.add_apply,map_add,include_spec,low_spec,high_spec,he.1]
  simp_rw [he.2 i]
  rw [div_rot]
  exact reconstruct_identity n (represent 0 (v i))

abbrev Drift := Vec →L[ℝ] Data

def recoverField (hn : s ≤ 2*n) (A : Drift) (v : Vec) (a : Data) :=
  solve ((high s n).comp A) (low hn v + high s n a)

theorem transfer (h : 0 ≤ s) (hn : s ≤ 2*n) {A W : Drift} {v : Vec} {a b : Data}
    (ha : ‖(high s n).comp A‖ < 1) (hw : ‖(high 0 n).comp W‖ < 1)
    (hc : ∀ u, Matches s (A u) (W (includeVec h u)))
    (hb : Matches s a b) (he : Equation v (W v + b)) :
    includeVec h (recoverField hn A v a) = v := by
  unfold recoverField
  rw [solve_agree (includeVec h) ha hw (fun u => high_compatible h n (hc u))]
  symm
  apply solve_unique hw
  rw [map_add,high_compatible h n hb]
  change v - high 0 n (W v) = _
  have hh := reconstruct_eq h hn he
  rw [map_add] at hh
  exact sub_eq_of_eq_add (hh.symm.trans (by abel))

end Dust.Spectral.Spatial
