import Ring.TubeTransport
noncomputable section
open Dust.Finite Dust.Clock MeasureTheory Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 430000
variable {s ε : ℝ} {Y : XY → XY}


theorem revolve_descent (he : ε ∈ Ioc (0:ℝ) (1/24)) {F : XY → XY}
    (ho : ∀ p, 3 < rad p → F p = p)
    (hp : ∀ p, rad p ≤ 3 → 0 < 1 + ε * (F p).1)
    (hb : Function.Bijective (revolve ε F)) : Function.Bijective F := by
  let c := fun p : XY => cylinder ![1 + ε * p.1, ε * p.2] 0
  have pos (p : XY) : 0 < 1 + ε * p.1 ↔ 0 < 1 + ε * (F p).1 := by
    rcases le_or_gt (rad p) 3 with h|h
    · exact iff_of_true (scaled_positive he h) (hp p h)
    rw [ho p h]
  constructor
  · intro p q h
    by_cases ht : 0 < 1 + ε * p.1
    · have hq : 0 < 1 + ε * q.1 := by rw [pos q,← h,← pos p]; exact ht
      have hc : c p = c q := hb.injective (by
        unfold c
        rw [revolve_cylinder he.1 _ _ ht,revolve_cylinder he.1 _ _ hq,h])
      exact (sectionAt_cylinder he.1 p ht 0).symm.trans
        ((congrArg (sectionAt ε) hc).trans (sectionAt_cylinder he.1 q hq 0))
    have hq : ¬0 < 1 + ε * q.1 := by rw [pos q,← h,← pos p]; exact ht
    rwa [ho p (lt_of_not_ge (fun e => ht (scaled_positive he e))),
      ho q (lt_of_not_ge (fun e => hq (scaled_positive he e)))] at h
  intro p
  rcases le_or_gt (rad p) 3 with h|h
  · obtain ⟨x,hx⟩ := hb.surjective (c p)
    refine ⟨sectionAt ε x,?_⟩
    have hs : F (sectionAt ε x) = sectionAt ε (revolve ε F x) := by
      rcases le_or_gt (rad (sectionAt ε x)) 3 with t|t
      · obtain ⟨θ,hθ⟩ := section_cylinder he.1 x
        conv => rhs; rw [← hθ,revolve_cylinder he.1 _ _ (scaled_positive he t),
          sectionAt_cylinder he.1 _ (hp _ t)]
      rw [revolve_fixed he.1 (ho _ t),ho _ t]
    rw [hs,hx]
    exact sectionAt_cylinder he.1 p (scaled_positive he h) 0
  exact ⟨p,ho p h⟩

end Dust.Spectral.Spatial
