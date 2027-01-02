import Ring.SourceCoordinate
import Ring.CutCoord
import Ring.BandFormula

noncomputable section
open Dust.Finite MeasureTheory
open scoped ContDiff
namespace Dust.Spectral
variable {r : ℝ} {u : XY → XY} {k : NNReal} {F G : XY → ℝ}
set_option maxHeartbeats 1600000

def BandRep {t : ℝ} (ht : 1 < t) (u : XY → XY) (F : XY → ℝ) (v : Coeff) :=
  ∀ p, fderiv ℝ diskCutoff (xy p) ≠ 0 → sobolevEmbed ht v p = (F (deform u (xy p)) : ℂ)

theorem BandRep.neg {t : ℝ} {ht : 1 < t} {v : Coeff} (h : BandRep ht u F v) :
    BandRep ht u (-F) (-v) := by
  intro p hp
  simp [h p hp]

def bandCoord (hr : 1 < r-1) (x v : Pair) : Coeff :=
  let a := (cut_coord hr (1,0)).choose
  let b := (cut_coord hr (0,1)).choose
  let m := strongMul hr
  m v.1 (a + m (partialOp r 1 x.2) a - m (partialOp r 0 x.2) b) +
  m v.2 (b + m (partialOp r 0 x.1) b - m (partialOp r 1 x.1) a)

theorem band_smooth (hr : 1 < r-1) :
    ContDiff ℝ ∞ (fun z : Pair × Pair => bandCoord hr z.1 z.2) := by
  unfold bandCoord
  fun_prop

theorem band_rep {hr : 1 < r-1} {x v : Pair} (H : ChartInputs hr u x)
    (hf : BandRep hr u F v.1) (hg : BandRep hr u G v.2) :
    Represents hr (bandCoord hr x v) (bandValue u F G) := by
  intro p
  simp only [bandCoord,map_add,map_sub,add_apply,sub_apply,strongMul_apply,
    (cut_coord hr (1,0)).choose_spec,(cut_coord hr (0,1)).choose_spec,H.fx,H.fy,H.gx,H.gy]
  by_cases hp : fderiv ℝ diskCutoff (xy p) = 0
  · simp [bandValue,hp]
  rw [hf p hp,hg p hp,bandValue,expand_cut _ (cofX _ _),expand_cut _ (cofZ _ _)]
  simp only [cofX,cofZ,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_neg]
  ring

end Dust.Spectral
