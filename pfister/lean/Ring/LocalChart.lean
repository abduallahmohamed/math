import Ring.NearIdentity
import Ring.LabelEquations
import Ring.Cutoff
import Ring.WeakProduct

noncomputable section
open MeasureTheory Real Set
namespace Dust.Finite

variable {u : XY → XY} {k : NNReal} {s : Set XY}

structure LocalChart (u : XY → XY) (k : NNReal) (s : Set XY) : Prop extends SmallChange u k where
  displacement : ∀ p ∈ closedRegion 3, ‖u p‖ ≤ 1/2
  inside : ∀ p ∈ s, p.1^2+p.2^2 ≤ 4

namespace LocalChart
variable (h : LocalChart u k s)
include h

lemma image_small {p : XY} (hp : p ∈ closedRegion 3) :
    (deform u p).1^2+(deform u p).2^2 < 4^2 := by
  have hd := h.displacement p hp
  rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs] at hd
  have h1 : (u p).1^2 ≤ 1/4 := by nlinarith [hd.1,sq_abs (u p).1,abs_nonneg (u p).1]
  have h2 : (u p).2^2 ≤ 1/4 := by nlinarith [hd.2,sq_abs (u p).2,abs_nonneg (u p).2]
  change p.1^2+p.2^2 ≤ 3^2 at hp
  change (p.1+(u p).1)^2+(p.2+(u p).2)^2 < 4^2
  nlinarith [sq_nonneg (p.1-4*(u p).1),sq_nonneg (p.2-4*(u p).2)]

lemma image_source (p : XY) (hp : p ∈ s) : deform u p ∈ closedRegion 4 :=
  (h.image_small (p := p) (show p.1^2+p.2^2 ≤ 3^2 by linarith [h.inside p hp])).le

lemma cutoff_zero (q : XY) (hq : 4^2 ≤ q.1^2+q.2^2) :
    (diskCutoff ∘ undo u) q = 0 := by
  apply diskCutoff_zero
  by_contra! hq'
  have hm := h.image_small (p := undo u q) (show _ ≤ (3:ℝ)^2 by linarith)
  rw [h.right q] at hm
  exact hm.not_ge hq

end LocalChart
end Dust.Finite
