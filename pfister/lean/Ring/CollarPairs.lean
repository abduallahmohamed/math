import Ring.PointRing

open Dust.Finite Dust.Clock Set
open scoped ContDiff
namespace Dust.Spectral

theorem collar_pair {u : XY → XY} {k : NNReal}
    (hc : LocalChart u k (closedRegion (3/2))) {x : XY} (hx : x ∈ closedRegion 2)
    (hr : 3/2 < rad x) (y : ↥(closedRegion (3/2))) :
    (deform u x,deform u y.val) ∈ pairDomain := by
  have hn : x ≠ y.val := by
    intro h
    rw [h] at hr
    exact hr.not_ge (Real.sqrt_le_iff.mpr ⟨by norm_num, y.property⟩)
  have hx3 : x ∈ closedRegion 3 := by
    change x.1^2+x.2^2 ≤ 2^2 at hx
    change x.1^2+x.2^2 ≤ 3^2
    linarith
  have hbound (p : XY) (hp : p ∈ closedRegion 4) : |p.1| < 5 := by
    change p.1^2+p.2^2 ≤ 4^2 at hp
    apply abs_lt.mpr
    constructor <;> nlinarith [sq_nonneg p.2]
  have h1 := hbound (deform u x) (hc.image_small hx3).le
  have h2 := hbound (deform u y.val) (hc.image_source y.val y.property)
  refine ⟨lt_trans h2 (by norm_num),?_,away_sq (hc.left.injective.ne hn)⟩
  exact lt_of_le_of_lt (abs_sub _ _) (by linarith)

theorem radial_smooth_pair (a b : ℝ) {e : ℝ} (he : e ∈ Ioc (0:ℝ) (1/24)) :
    ContDiffOn ℝ ∞ (fun r : XY × XY => sample id (radialPart e a b) r.2 r.1) pairDomain := by
  let f := fun q r => angleKernel a b q (pairData r)
  have h : AngleRegular pairDomain f := by
    intro q hq y hy
    exact (angle_smooth a b hq (show pairData y ∈ away from hy)).comp
      (f := fun r : Angular × XY × XY => (r.1,pairData r.2)) (q,y) (by unfold pairData; fun_prop)
  exact (h.smooth pair_open ⟨he.1.le,he.2⟩).congr
    (fun r _ => (avg_force he.1 a b (pairData r)).symm)

end Dust.Spectral
