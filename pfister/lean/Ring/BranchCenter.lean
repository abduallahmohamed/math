import Ring.BranchRhs
import Ring.Inversion
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 280000

open Filter Topology
variable {s : ℝ}

open Dust.Finite
variable {r : ℝ} {hs : 3/2 < s-1} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {u : E → Motion hs} {δ : E → ℝ} {a : SourceArray hs r}
  {ε : ℝ} {t : E → ℝ} {W : E → XY → XY}

theorem branch_amplitude {b c : SourceArray hs r} (he : branchMetric hs r 0 b = branchMetric hs r 0 c)
    (i j : Index) : amplitude hs r (b i j) = amplitude hs r (c i j) := by
  apply BoundedContinuousFunction.ext
  intro p
  have h := congrArg (fun F : Metric => F (movedPoint (canonicalChart hs) 0 p) i j) he
  have hm := (movingDensity_apply (canonicalChart hs)).self_of_nhds
  simp only [branchMetric,hm] at h
  have hp : 0 < massWeight p := by have := radius_nn p; unfold massWeight; positivity
  exact mul_left_cancel₀ hp.ne' h

theorem branch_center {b c : SourceArray hs r} (he : branchMetric hs r 0 b = branchMetric hs r 0 c)
    (v : Motion hs) (d : SourceArray hs r) :
    branchMetric hs r v (d + (b-c)) = branchMetric hs r v d := by
  funext p
  apply Matrix.ext
  intro i j
  simp only [branchMetric,Pi.add_apply,Pi.sub_apply,map_add,map_sub,branch_amplitude he,
    sub_self,add_zero]

def TrialMatterPatch (hs : 3/2 < s-1) (r : ℝ) (x : E) (a : SourceArray hs r)
    (u : E → Motion hs) (δ : E → ℝ) (ε : ℝ) (t : E → ℝ) (W : E → XY → XY) :=
  CompactMatter hs r (x,a) (u ∘ Prod.fst) (δ ∘ Prod.fst) ε (t ∘ Prod.fst)
    (W ∘ Prod.fst) Prod.snd

theorem field_rhs (hr : 1 ≤ r) (hu : LocalMotion hs r x u)
    (hd : ContDiffAt ℝ ∞ δ x) (h0 : δ x = 0)
    (hm : TrialMatterPatch hs r x a u δ ε t W) :
    ∃ A : E × SourceArray hs r → SourceArray hs r, ContDiffAt ℝ ∞ A (x,a) ∧
      (∀ᶠ y in 𝓝 (x,a), branchMetric hs r (u y.1) (A y) =
        einsteinSource (δ y.1) ε (t y.1) (W y.1) (physicalBranch hs r (u y.1) y.2)) ∧
      ∀ y z, (∀ i j, amplitude hs r (A y i j) = amplitude hs r (A z i j)) → A y = A z := by
  have hv : LocalMotion hs r (x,a) (u ∘ Prod.fst) :=
    ⟨hu.1.comp _ contDiffAt_fst,hu.2.1,(show Tendsto Prod.fst (𝓝 (x,a)) (𝓝 x) from continuousAt_fst).eventually hu.2.2⟩
  exact branch_rhs hr hv contDiffAt_snd (hd.comp _ contDiffAt_fst) h0 hm

end Dust.Spectral.Spatial
