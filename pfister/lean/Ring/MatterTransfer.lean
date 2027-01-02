import Ring.Candidate
import Ring.MatterTube

open Dust.Finite Dust.Clock Set Filter Topology
namespace Dust.Spectral

/-- Agreement on the larger disk fixes both the placement and the derivative
at every matter label, including the boundary of the unit disk. -/
theorem matter_transfer {W Y : XY → XY} {δ ε : ℝ} {H : Metric}
    (h : EqOn W Y (closedRegion 2))
    (hp : ∀ a, rad a ≤ 1 → RelMotion.MatterRegion δ (radiusAt ε W a) ε (areaAt W a)
      (sectionVelocity W a) (onRing ε W H a)) :
    ∀ a, rad a ≤ 1 → RelMotion.MatterRegion δ (radiusAt ε Y a) ε (areaAt Y a)
      (sectionVelocity Y a) (onRing ε Y H a) := by
  intro a ha
  have he : deform W =ᶠ[𝓝 a] deform Y := by
    filter_upwards [rad_cont.continuousAt.eventually
      (gt_mem_nhds (show rad a < 2 by linarith))] with b hb
    have hm : b ∈ closedRegion 2 := (Real.sqrt_le_iff.mp (le_of_lt hb)).2
    exact congrArg (b + ·) (h hm)
  have hd := he.fderiv_eq (𝕜 := ℝ)
  simpa only [radiusAt,areaAt,sectionVelocity,onRing,Function.comp_apply,atMeridian,
    he.eq_of_nhds,hd] using hp a ha

end Dust.Spectral
