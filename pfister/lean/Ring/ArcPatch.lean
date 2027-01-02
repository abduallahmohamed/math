import Ring.ArcRadial
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section
open Dust.Finite Set Filter Topology
open scoped ContDiff Manifold
namespace Dust.Spectral

/-- Local smooth extensions on a closed set can be patched without changing
their common values on that set. -/
theorem arc_patch {S : Set XY} (hs : IsClosed S) {f : XY → XY}
    (h : ∀ x ∈ S, ∃ g : XY → XY,
      (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y) ∧ g =ᶠ[𝓝[S] x] f) :
    ∃ g : XY → XY, ContDiff ℝ ∞ g ∧ EqOn g f S := by
  let t : XY → Set XY := fun x => {v | x ∈ S → v = f x}
  have ht : ∀ x, Convex ℝ (t x) := by
    intro x
    by_cases hx : x ∈ S
    · simp [t,hx]
    · simpa [t,hx] using (convex_univ : Convex ℝ (univ : Set XY))
  have hl : ∀ x : XY, ∃ U ∈ 𝓝 x, ∃ g : XY → XY, ContDiffOn ℝ ∞ g U ∧ ∀ y ∈ U, g y ∈ t y := by
    intro x
    by_cases hx : x ∈ S
    · obtain ⟨g,hg,he⟩ := h x hx
      have hv : ∀ᶠ y in 𝓝 x, y ∈ S → g y = f y := eventually_nhdsWithin_iff.mp he
      exact ⟨_,hg.and hv,g,fun _ hy => hy.1.contDiffWithinAt, fun _ hy => hy.2⟩
    · exact ⟨Sᶜ, hs.isOpen_compl.mem_nhds hx, fun _ => 0, contDiffOn_const,
        fun _ hy hy' => (hy hy').elim⟩
  obtain ⟨g,hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local (n := ⊤) 𝓘(ℝ, XY) ht
    (by simpa only [contMDiffOn_iff_contDiffOn] using hl)
  exact ⟨g,contMDiff_iff_contDiff.mp g.contMDiff,fun x hx => hg x hx⟩

end Dust.Spectral
