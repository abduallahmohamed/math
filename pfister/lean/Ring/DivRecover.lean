import Ring.ExtendedBranch

noncomputable section
open Dust.Finite Dust.Bootstrap MeasureTheory
namespace Dust.Spectral
variable {r : ℝ} {n : ℕ}
set_option maxHeartbeats 1800000

/-- The recovered coefficient pair satisfies the strong divergence and curl
system, with the same distributional realization as the original pair. -/
theorem div_recover {hr : 1 < r-1} (hn : r ≤ 2*n) {u : XY → XY} {k : NNReal}
    {s : Set XY} {w F G : XY → ℝ} {q : Shape} {a : Coeff} {v b : Pair}
    (h : LocalChart u k s) (hs : MeasurableSet s) (hx : ShapeRep hr u q.2)
    (he : 0 ≤ q.1) (he' : q.1 ≤ 1/24) (hz : ‖radiusOp hr q‖ < 1)
    (ha : Represents hr a (s.indicator w)) (hf : BandRep hr u F b.1) (hg : BandRep hr u G b.2)
    (hv : RealPair v (localized u F) (localized u G))
    (hp : ∀ ψ, ContDiff ℝ 1 ψ → fluxEquation u s w q.1 F G ψ)
    (hw : ‖(qAction n 0).op‖ * cost k q.1 < 1)
    (hc : ‖(qAction n r).op‖ * ‖shapeOp hr q‖ < 1) :
    let z := recover hr hn ((q,a,b),v)
    (lAction r).op z = shapeOp hr q z + forceCoord hr q a b ∧
    realize r z = realize 0 v := by
  intro z
  have hzv : realize r z = realize 0 v :=
    recover_spec hn h hs hx he he' hz ha hf hg hv hp hw hc
  refine ⟨?_,hzv⟩
  obtain ⟨M,D,hm,hd,_⟩ := weak_chart h he he'
  have hr' : 0 ≤ r := by linarith
  have hvz : inclusion hr' z = v :=
    realize_injective 0 ((inclusion_spec hr' z).trans hzv)
  have hcompat : realize (r-1) (shapeOp hr q z) = realize (-1) (weakOp M D v) := by
    rw [← hvz,weak_spec,shapeOp_eq h.toSmallChange hx hz]
    exact (makeChart h.toSmallChange hx hz).compatible hm hd z
  apply realize_injective (r-1)
  rw [(lAction r).spec,hzv,map_add,hcompat]
  exact distribution_eq hm hd hv (forcing_spec h hs hx hz ha hf hg) hp

end Dust.Spectral
