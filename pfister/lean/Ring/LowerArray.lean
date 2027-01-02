import Ring.LowerWeighted
import Ring.LowerGeometry

noncomputable section
namespace Dust.Spectral.Spatial

variable {s : ℝ}

/-- Lower every source component to the common third order. -/
def lowerArray (hs : 3/2 < s-1) (h : 3 ≤ s) :
    SourceArray hs 8 →L[ℝ] SourceArray thirdOrder 8 :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
    let row : SourceArray hs 8 →L[ℝ] (Index → weightedSource hs 8) := .proj i
    let entry : (Index → weightedSource hs 8) →L[ℝ] weightedSource hs 8 := .proj j
    (lowerWeighted hs thirdOrder h 8).comp (entry.comp row)

theorem lowerArray_metric (hs : 3/2 < s-1) (h : 3 ≤ s) (v : Motion hs)
    (a : SourceArray hs 8) :
    branchMetric thirdOrder 8 (lowerMotion hs thirdOrder h v) (lowerArray hs h a) =
      branchMetric hs 8 v a := by
  have hp : movedPoint (canonicalChart thirdOrder) (lowerMotion hs thirdOrder h v) =
      movedPoint (canonicalChart hs) v := by
    funext p
    rw [movedPoint,movedPoint,lowerMotion_apply]
  funext p i j
  change movingDensity (canonicalChart thirdOrder) (lowerMotion hs thirdOrder h v)
      (amplitude thirdOrder 8 (lowerWeighted hs thirdOrder h 8 (a i j))) p =
    movingDensity (canonicalChart hs) v (amplitude hs 8 (a i j)) p
  rw [lowerWeighted_amp,movingDensity,movingDensity,hp]

theorem source_scalar (hs : 3/2 < s-1) (b : weightedSource hs 8) (p : Space) :
    scalar hs b.val.1.val.2 p = sourceField (amplitude hs 8 b) p :=
  congrArg Complex.re (source_rep hs b.val.1 (WithLp.toLp 2 p))

end Dust.Spectral.Spatial
