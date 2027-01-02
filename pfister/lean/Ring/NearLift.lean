import Ring.BranchLift
noncomputable section
open Filter Topology
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 400000

variable {s r : ℝ} {hs : 3/2 < s-1} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {u : E → Motion hs}

/-- The amplitude is fixed by the field. Projecting to the canonical shells
therefore makes all local lifts agree wherever they represent the same field. -/
theorem near_patch_source {f : E → Space → ℝ} (hr : 1 ≤ r)
    (hf : ∀ᶠ z in 𝓝 x, LocalPatch hs 4 r z f) :
    ∃ B : E → weightedSource hs r, (∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ B z) ∧
      (∀ᶠ y in 𝓝 x, sourceField (amplitude hs r (B y)) = f y) ∧
      ∀ y z, amplitude hs r (B y) = amplitude hs r (B z) → B y = B z := by
  obtain ⟨P,hP,hpe,_⟩ := source_projector hs hr
  have chooseRep (y : E) : ∃ v : weightedSource hs r,
      ∀ w : weightedSource hs r, sourceField (amplitude hs r w) = f y →
        amplitude hs r v = amplitude hs r w := by
    by_cases h : ∃ v : weightedSource hs r, sourceField (amplitude hs r v) = f y
    · obtain ⟨v,hv⟩ := h
      refine ⟨v,fun w hw => ?_⟩
      apply BoundedContinuousFunction.ext
      intro p
      have hp : 0 < massWeight p := by have := radius_nn p; unfold massWeight; positivity
      exact mul_left_cancel₀ hp.ne' (congrFun (hv.trans hw.symm) p)
    exact ⟨0,fun w hw => (h ⟨w,hw⟩).elim⟩
  choose A hA using chooseRep
  refine ⟨P ∘ A,?_,?_,?_⟩
  · filter_upwards [hf] with z hz
    obtain ⟨B,hb,hB,_⟩ := hz.source hr
    apply (P.contDiff.contDiffAt.comp z hb).congr_of_eventuallyEq
    filter_upwards [hB] with y hy
    exact (hpe _ _).mpr (hA y (B y) hy)
  · obtain ⟨B,_,hB,_⟩ := hf.self_of_nhds.source hr
    filter_upwards [hB] with y hy
    rw [Function.comp_apply,hP,hA y (B y) hy,hy]
  intro y z h
  simp only [Function.comp_apply,hP] at h
  exact (hpe _ _).mpr h

theorem near_branch_lift {F : E → Metric} (hr : 1 ≤ r) (hu : LocalMotion hs r x u)
    (hf : ∀ i j, ∀ᶠ z in 𝓝 x, LocalPatch hs 4 r z
      (fun y p => F y (movedPoint (canonicalChart hs) (u y) p) i j)) :
    ∃ A : E → Index → Index → weightedSource hs r, (∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ A z) ∧
      (∀ᶠ y in 𝓝 x, branchMetric hs r (u y) (A y) = F y) ∧
      ∀ y z, (∀ i j, amplitude hs r (A y i j) = amplitude hs r (A z i j)) → A y = A z := by
  choose B hB using fun i j => near_patch_source hr (hf i j)
  refine ⟨fun y i j => B i j y,?_,?_,fun y z h => funext fun i => funext fun j =>
    (hB i j).2.2 y z (h i j)⟩
  · filter_upwards [eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (hB i j).1] with z hz
    exact contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => hz i j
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
