import Ring.NearImplicit
import Ring.FreeRhs
import Ring.FieldUnique
import Ring.FieldInvariant
import Ring.FieldResidual
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 800000

open Filter Topology
variable {s : ℝ}

open Dust.Finite
variable {r : ℝ} {hs : 3/2 < s-1} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {u : E → Motion hs} {δ : E → ℝ} {a : SourceArray hs r}
  {ε : ℝ} {t : E → ℝ} {W : E → XY → XY}

variable {d : ℝ} {bb : 1 < d-1} {Q : E → FreeArgs bb}
def FreeNearRhs (hs : 3/2 < s-1) (r : ℝ) (x : E) (a : SourceArray hs r)
    (u : E → Motion hs) (δ : E → ℝ) (ε : ℝ) (t : E → ℝ) (W : E → XY → XY)
    (bb : 1 < d-1) (Q : E → FreeArgs bb) : Prop :=
    ∃ A : E × SourceArray hs r → SourceArray hs r, (∀ᶠ y in 𝓝 (x,a), ContDiffAt ℝ ∞ A y) ∧
      (∀ᶠ y in 𝓝 (x,a), branchMetric hs r (u y.1) (A y) =
        freeSource bb (δ y.1) ε (t y.1) (W y.1) (Q y.1) (physicalBranch hs r (u y.1) y.2)) ∧
      ∀ y z, (∀ i j, amplitude hs r (A y i j) = amplitude hs r (A z i j)) → A y = A z

theorem free_near_solution [CompleteSpace E] (hu : u x = 0) (h0 : δ x = 0)
  (hbase : ∀ H, freeSource bb 0 ε (t x) (W x) (Q x) H = sourceLimit ε (W x))
  (ha : branchMetric hs r 0 a = sourceLimit ε (W x))
  (hm : FreeNearRhs hs r x a u δ ε t W bb Q) :
    ∃ φ : E → SourceArray hs r, φ x = a ∧
      (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ φ y) ∧
      ∀ᶠ y in 𝓝 x, FreeLaw bb (δ y) ε (t y) (W y) (Q y) (branchMetric hs r (u y) (φ y)) := by
  obtain ⟨A,hA,hB,hC⟩ := hm
  have hz : ∀ᶠ c in 𝓝 a, branchMetric hs r 0 (A (x,c)) = sourceLimit ε (W x) := by
    have ht : Tendsto (fun c => (x,c)) (𝓝 a) (𝓝 (x,a)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [ht.eventually hB] with c hc
    simpa only [hu,h0,hbase] using hc
  have heq := ha.trans hz.self_of_nhds.symm
  let D := a - A (x,a)
  let K := fun y => A y + D
  let F := fun y : E × SourceArray hs r => y.2 - K y
  have hF : ContDiffAt ℝ ∞ F (x,a) := contDiffAt_snd.sub (hA.self_of_nhds.add contDiffAt_const)
  have hslice : ∀ᶠ c in 𝓝 a, F (x,c) = c - a := by
    filter_upwards [hz] with c hc
    have h := hC (x,c) (x,a) (branch_amplitude (hc.trans hz.self_of_nhds.symm))
    change c - (A (x,c) + (a - A (x,a))) = c - a
    rw [h]
    abel
  obtain ⟨φ,hφ,hdφ,hsol,_⟩ := Inversion.field_branch hF hslice
  have ht : Tendsto (fun y => (y,φ y)) (𝓝 x) (𝓝 (x,a)) := by
    rw [← hφ]
    exact tendsto_id.prodMk_nhds hdφ.continuousAt
  refine ⟨φ,hφ,near_implicit_slice (F := F) ?_ hdφ.continuousAt hsol ?_,?_⟩
  · rw [hφ]
    filter_upwards [hA] with y hy
    exact contDiffAt_snd.sub (hy.add contDiffAt_const)
  · rw [hφ]
    exact hslice
  filter_upwards [ht.eventually hB,hsol] with y hb hroot
  have hk : φ y = K (y,φ y) := sub_eq_zero.mp hroot
  exact (congrArg (branchMetric hs r (u y)) hk).trans ((branch_center heq _ _).trans hb)

end Dust.Spectral.Spatial
