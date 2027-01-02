import Ring.ForceCertificate
import Ring.Response

noncomputable section
open Dust.Finite
open scoped ContDiff
namespace Dust.Spectral
variable {r : ℝ}
set_option maxHeartbeats 1800000

def shapeRow (hr : 1 < r-1) (x : Pair) : Pair →L[ℝ] Coeff :=
  (columnOp hr (partialOp r 1 (-x.2)) (-partialOp r 0 (-x.2))).comp first +
  (columnOp hr (partialOp r 1 x.1) (-partialOp r 0 x.1)).comp second

def shapeOp (hr : 1 < r-1) (q : Shape) : Op :=
  (shapeRow hr q.2).prod ((shapeRow hr q.2).comp rotate) - strongDrift hr (driftCoord hr q)

theorem shapeOp_eq {hr : 1 < r-1} {q : Shape} {u : XY → XY} {k : NNReal}
    (h : SmallChange u k) (hx : ShapeRep hr u q.2) (hz : ‖radiusOp hr q‖ < 1) :
    shapeOp hr q = (makeChart h hx hz).correctionOp := rfl

theorem row_smooth (hr : 1 < r-1) : ContDiff ℝ ∞ (shapeRow hr) := by
  unfold shapeRow columnOp
  fun_prop

private lemma prod_smooth {a b : Shape → Pair →L[ℝ] Coeff} {q : Shape}
    (ha : ContDiffAt ℝ ∞ a q) (hb : ContDiffAt ℝ ∞ b q) :
    ContDiffAt ℝ ∞ (fun x => (a x).prod (b x)) q := by
  let T : ((Pair →L[ℝ] Coeff) × (Pair →L[ℝ] Coeff)) ≃ₗᵢ[ℝ] Op :=
    ContinuousLinearMap.prodₗᵢ ℝ
  exact T.toContinuousLinearEquiv.contDiff.contDiffAt.comp
    (f := fun x => (a x,b x)) q (ha.prodMk hb)

theorem shapeOp_smooth {hr : 1 < r-1} {q : Shape} (hz : ‖radiusOp hr q‖ < 1) :
    ContDiffAt ℝ ∞ (shapeOp hr) q := by
  have h : ContDiffAt ℝ ∞ (fun x : Shape => shapeRow hr x.2) q :=
    ((row_smooth hr).comp contDiff_snd).contDiffAt
  exact (prod_smooth h (h.clm_comp (contDiffAt_const (c := rotate)))).sub
    (prod_smooth (((strongMul hr).contDiff.contDiffAt.comp q (drift_smooth_at hr q hz)).clm_comp
      (contDiffAt_const (c := first.comp (down r)))) (contDiffAt_const (c := 0)))

theorem forceCoord_smooth {hr : 1 < r-1} {q : Shape} (hz : ‖radiusOp hr q‖ < 1)
    (a : Coeff) (v : Pair) :
    ContDiffAt ℝ ∞ (fun z : Shape × Coeff × Pair => forceCoord hr z.1 z.2.1 z.2.2) (q,a,v) := by
  have hd := (density_smooth hz a).comp (f := fun z : Shape × Coeff × Pair => (z.1,z.2.1))
    (q,a,v) (by fun_prop)
  have hb := (band_smooth hr).comp (f := fun z : Shape × Coeff × Pair => (z.1.2,z.2.2))
    (by fun_prop)
  have hc := (band_smooth hr).comp (f := fun z : Shape × Coeff × Pair => (z.1.2,rotate z.2.2))
    (by fun_prop)
  exact ((hd.const_smul (2*Real.pi)).add hb.contDiffAt).prodMk hc.contDiffAt

end Dust.Spectral
