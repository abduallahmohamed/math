import Ring.BranchGravity
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 280000

open Filter Topology
variable {s : ℝ}

open Dust.Finite
variable {r : ℝ} {hs : 3/2 < s-1} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {u : E → Motion hs} {δ : E → ℝ} {b : E → Index → Index → weightedSource hs r}

theorem compact_patch {f : E → Space → ℝ} (hr : 1 ≤ r)
    {A : E → Coeff} (ha : ContDiffAt ℝ ∞ A x)
    (he : ∀ᶠ y in 𝓝 x, (∀ p : Domain, sobolevEmbed hs (A y) p = (f y p.ofLp : ℂ)) ∧
      ∀ p, r ≤ radial p → f y p = 0) : LocalPatch hs 4 r x f := by
  refine ⟨fun y => (A y,0),ha.prodMk contDiffAt_const,?_⟩
  filter_upwards [he] with y hy
  refine ⟨fun p _ => hy.1 p,?_⟩
  intro j p hl _
  have h := dyad_bound hr j
  have hd : 0 ≤ dyad r j := by linarith
  have hp : r ≤ radial (dyad r j • p.ofLp) := by
    rw [radial_scale,abs_of_nonneg hd]
    exact h.trans (le_mul_of_one_le_right hd hl)
  simp [rescale,hy.2 _ hp]

theorem branch_lift {F : E → Metric} (hr : 1 ≤ r) (hu : LocalMotion hs r x u)
    (hf : ∀ i j, LocalPatch hs 4 r x
      (fun y p => F y (movedPoint (canonicalChart hs) (u y) p) i j)) :
    ∃ A : E → Index → Index → weightedSource hs r, ContDiffAt ℝ ∞ A x ∧
      (∀ᶠ y in 𝓝 x, branchMetric hs r (u y) (A y) = F y) ∧
      ∀ y z, (∀ i j, amplitude hs r (A y i j) = amplitude hs r (A z i j)) → A y = A z := by
  choose B hB using fun i j => (hf i j).source hr
  refine ⟨fun y i j => B i j y,contDiffAt_pi.mpr fun i =>
    contDiffAt_pi.mpr fun j => (hB i j).1,?_,fun y z h => funext fun i => funext fun j =>
      (hB i j).2.2 y z (h i j)⟩
  have ht : Tendsto u (𝓝 x) (𝓝 0) := hu.2.1 ▸ hu.1.continuousAt.tendsto
  let L := canonicalChart hs
  filter_upwards [ht.eventually (moved_regular L),ht.eventually (movingDensity_apply L),
    eventually_all.mpr fun i => eventually_all.mpr fun j => (hB i j).2.1] with y hy he hb
  funext z
  obtain ⟨p,rfl⟩ := hy.1.surjective z
  apply Matrix.ext
  intro i j
  unfold branchMetric
  rw [he]
  exact congrFun (hb i j) p

end Dust.Spectral.Spatial
