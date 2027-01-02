import Ring.NewtonBranch

open Dust.Finite Dust.Clock Filter Topology Set

namespace Dust.Spectral

/-- A fixed nonzero shift separates the field point from the source.
Outside the source region the weighted interaction vanishes locally. -/
theorem shifted_cont {u : XY → XY} {k : NNReal} {e a b : ℝ}
    (hc : LocalChart u k (closedRegion (3/2))) (he : e ∈ Ioc (0:ℝ) (1/24))
    {z : XY} (hz : z ≠ 0) :
    ContinuousOn (fun x => density (x-z) *
      sample (deform u) (radialPart e a b) (x-z) (deform u x)) (closedRegion 2) := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  have hs : Continuous (fun y : XY => y-z) := continuous_id.sub continuous_const
  by_cases hy : x-z ∈ closedRegion (3/2)
  · have hx3 : x ∈ closedRegion 3 := by
      change x.1^2+x.2^2 ≤ 2^2 at hx
      change x.1^2+x.2^2 ≤ 3^2
      linarith
    have h1 := weight_positive he.1.le he.2 (hc.image_source _ hy)
    have h2 := weight_positive he.1.le he.2 (p := deform u x) (hc.image_small hx3).le
    unfold radialWeight at h1 h2
    have h3 : 0 < 1+e*(deform u (x-z)).1 +
        e*((deform u x).1-(deform u (x-z)).1) := by linarith
    have hn : x ≠ x-z := by exact fun h => hz (sub_eq_self.mp h.symm)
    have hf := force_continuousAt (a := a) (b := b) he.1
      (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) h1) h3
      (away_sq (hc.left.injective.ne hn))
    have hd := hc.forward.continuous
    exact (Clock.density_smooth.continuous.comp hs).continuousAt.mul
      (hf.comp (f := fun y : XY => (1+e*(deform u (y-z)).1,
        (deform u y).1-(deform u (y-z)).1, (deform u y).2-(deform u (y-z)).2)) (by fun_prop))
  · apply continuousAt_const (y := (0:ℝ)) |>.congr
    filter_upwards [hs.continuousAt ((compact_closedRegion (3/2)).isClosed.isOpen_compl.mem_nhds
      (show x-z ∈ (closedRegion (3/2))ᶜ from hy))] with y h
    have h0 : density (y-z) = 0 := by
      by_contra hn
      exact h (density_support hn)
    simp [h0]

end Dust.Spectral
