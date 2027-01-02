import Ring.ForceSplit
import Ring.VelocityOrder
import Ring.VelocityPath
noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
open ForceLevels
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
variable {a b : ℝ}

theorem velocity_near {V U : XY → XY}
    (he : ∀ x ∈ closedRegion 2, V =ᶠ[𝓝 x] U) :
    ∀ᶠ p in 𝓝 (0:XY), ∀ x ∈ closedRegion 2, V (x+p) = U (x+p) := by
  let S := {q : XY × XY | V (q.2+q.1) = U (q.2+q.1)}
  have ht : ({0} : Set XY) ×ˢ closedRegion 2 ⊆ interior S := by
    rintro ⟨p,x⟩ ⟨hp,hx⟩
    change p = 0 at hp
    subst p
    apply mem_interior_iff_mem_nhds.mpr
    have h := (continuous_snd.add continuous_fst : Continuous (fun q : XY × XY => q.2+q.1)).tendsto (0,x)
    change Tendsto (fun q : XY × XY => q.2+q.1) (𝓝 (0,x)) (𝓝 (x+0)) at h
    rw [add_zero] at h
    exact h.eventually (he x hx)
  obtain ⟨A,B,hA,_,ha,hb,h⟩ := generalized_tube_lemma isCompact_singleton
    (compact_closedRegion _) isOpen_interior ht
  filter_upwards [hA.mem_nhds (ha (mem_singleton _))] with p hp
  exact fun x hx => interior_subset (h (Set.mk_mem_prod hp (hb hx)))

theorem velocity_trace (ha : 1 < a) (hb : 1 < b) (h : b ≤ a) (hab : a = b+1)
    (hb' : 3 < b) (k : ℕ) {U : XY → XY} (ho : MotionOrder (b+2*(k+1 : ℕ)) U) :
    ∃ (B : XY → DiskVector hb) (A : XY → DiskVector ha),
      ContDiff ℝ (↑(2*k+2:ℕ)) B ∧ ContDiff ℝ (↑(2*k+1:ℕ)) A ∧
      (∀ p, lowerVector ha hb h (A p) = B p) ∧
      ∀ᶠ p in 𝓝 (0:XY), ∀ x ∈ closedRegion 2,
        vectorValue hb (B p) x = sectionVelocity U (x+p) ∧
        vectorValue ha (A p) x = sectionVelocity U (x+p) := by
  obtain ⟨V,hv,_,he⟩ := velocity_order (by push_cast; linarith) ho
  obtain ⟨B,A,hB,hA,hl,hr⟩ := velocity_paths_global ha hb _ k hab (by push_cast; linarith) hv
  refine ⟨B,A,hB,hA,hl,?_⟩
  filter_upwards [velocity_near he] with p hp
  intro x hx
  rw [← hp x hx]
  exact hr p x hx

end Dust.Spectral.Spatial
