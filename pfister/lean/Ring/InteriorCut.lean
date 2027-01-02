import Ring.SpatialCutLap

noncomputable section
open scoped ContDiff
namespace Dust.Spectral.Spatial

structure Cut (U : Set Space) where
  val : Space → ℝ
  smooth : ContDiff ℝ ∞ val
  compact : HasCompactSupport val
  supp : tsupport val ⊆ U

namespace Cut
variable {U : Set Space}

private lemma der_supp (f : Space → ℝ) (i : Fin 3) :
    tsupport (partialD i.succ f) ⊆ tsupport f :=
  tsupport_fderiv_apply_subset ℝ (spacePart (basis i.succ))

def der (χ : Cut U) (i : Fin 3) : Cut U where
  val := partialD i.succ χ.val
  smooth := smooth_stationary_partial χ.smooth i.succ
  compact := χ.compact.fderiv_apply ℝ (spacePart (basis i.succ))
  supp := (der_supp χ.val i).trans χ.supp

def lap (χ : Cut U) : Cut U where
  val := spaceLap χ.val
  smooth := lap_smooth χ.smooth
  compact := lap_compact χ.compact
  supp := by
    refine Set.Subset.trans ?_ χ.supp
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra h
    apply hx
    refine Finset.sum_eq_zero fun i _ => ?_
    exact image_eq_zero_of_notMem_tsupport fun hi =>
      h (der_supp χ.val i (der_supp (partialD i.succ χ.val) i hi))

theorem zero (χ : Cut U) {x : Space} (hx : x ∉ U) : χ.val x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hx (χ.supp h)

end Cut
end Dust.Spectral.Spatial
