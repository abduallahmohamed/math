import Ring.ShapeSmooth

noncomputable section
open Dust.Finite Dust.Bootstrap MeasureTheory
open scoped ContDiff
namespace Dust.Spectral
variable {r : ℝ} {n : ℕ}
set_option maxHeartbeats 1800000

abbrev ResponseInputs := (Shape × Coeff × Pair) × Pair

def recover (hr : 1 < r-1) (hn : r ≤ 2*n) (z : ResponseInputs) : Pair :=
  solve (perturb n r (shapeOp hr z.1.1))
    ((sAction n hn).op z.2 + (qAction n r).op (forceCoord hr z.1.1 z.1.2.1 z.1.2.2))

theorem recover_smooth {hr : 1 < r-1} (hn : r ≤ 2*n) (z : ResponseInputs)
    (hz : ‖radiusOp hr z.1.1‖ < 1) (ha : ‖(qAction n r).op‖ * ‖shapeOp hr z.1.1‖ < 1) :
    ContDiffAt ℝ ∞ (recover hr hn) z := by
  have hA : ContDiffAt ℝ ∞ (fun y : ResponseInputs => perturb n r (shapeOp hr y.1.1)) z :=
    (contDiffAt_const (c := (qAction n r).op)).clm_comp
      ((shapeOp_smooth hz).comp (f := fun y : ResponseInputs => y.1.1) z (by fun_prop))
  have hB := (forceCoord_smooth hz z.1.2.1 z.1.2.2).comp
    (f := fun y : ResponseInputs => y.1) z (by fun_prop)
  have hi : ContDiffAt ℝ ∞ Ring.inverse (1 - perturb n r (shapeOp hr z.1.1)) :=
    contDiffAt_ringInverse ℝ (Units.oneSub _ (perturb_bound ha))
  exact (hi.comp z ((contDiffAt_const (c := 1)).sub hA)).clm_apply
    ((((sAction n hn).op.contDiff).comp contDiff_snd).contDiffAt.add
      ((qAction n r).op.contDiff.contDiffAt.comp z hB))

theorem recover_spec {hr : 1 < r-1} (hn : r ≤ 2*n) {u : XY → XY} {k : NNReal}
    {s : Set XY} {w F G : XY → ℝ} {q : Shape} {a : Coeff} {v b : Pair}
    (h : LocalChart u k s) (hs : MeasurableSet s) (hx : ShapeRep hr u q.2)
    (he : 0 ≤ q.1) (he' : q.1 ≤ 1/24) (hz : ‖radiusOp hr q‖ < 1)
    (ha : Represents hr a (s.indicator w)) (hf : BandRep hr u F b.1) (hg : BandRep hr u G b.2)
    (hv : RealPair v (localized u F) (localized u G))
    (hp : ∀ ψ, ContDiff ℝ 1 ψ → fluxEquation u s w q.1 F G ψ)
    (hw : ‖(qAction n 0).op‖ * cost k q.1 < 1)
    (hc : ‖(qAction n r).op‖ * ‖shapeOp hr q‖ < 1) :
    realize r (recover hr hn ((q,a,b),v)) = realize 0 v := by
  obtain ⟨M,D,hm,hd,hl⟩ := weak_chart h he he'
  have high := perturb_bound hc
  have low := perturb_bound ((mul_le_mul_of_nonneg_left hl (norm_nonneg _)).trans_lt hw)
  have hr' : 0 ≤ r := by linarith
  have e := distribution_eq hm hd hv (forcing_spec h hs hx hz ha hf hg) hp
  have compat (x : Pair) :
      realize (r-1) (shapeOp hr q x) = realize (-1) (weakOp M D (inclusion hr' x)) := by
    rw [weak_spec,shapeOp_eq h.toSmallChange hx hz]
    exact (makeChart h.toSmallChange hx hz).compatible hm hd x
  have hj := solve_agree (inclusion hr') high low (perturb_compat n hr' compat)
    ((sAction n hn).op v + (qAction n r).op (forceCoord hr q a b))
  have hj' := hj.trans (solve_unique low (weak_reconstruction hr' hn e)).symm
  exact (inclusion_spec hr' _).symm.trans (congrArg (realize 0) hj')

end Dust.Spectral
