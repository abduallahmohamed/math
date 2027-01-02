import Ring.PlaneCompactGain

noncomputable section
open Dust.Finite
open scoped ContDiff
namespace Dust.Spectral

variable {s t : ℝ} {x : Coeff} {f : XY → ℝ}

def planeLower (h : t ≤ s) : Coeff →L[ℝ] Coeff :=
  (ContinuousLinearMap.fst ℝ Coeff Coeff).comp
    ((inclusion h).comp (ContinuousLinearMap.inl ℝ Coeff Coeff))

theorem plane_rep_lower (hx : PlaneRep s x f) (h : t ≤ s) :
    PlaneRep t (planeLower h x) f := by
  obtain ⟨y,he,hy⟩ := hx
  have hl : represent t (planeLower h x) = represent s x :=
    congrArg Prod.fst (inclusion_spec h (x,0))
  exact ⟨y,hl.trans he,hy⟩

theorem labelDir_smooth_compact (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (v : XY) :
    ContDiff ℝ ∞ (labelDir v f) ∧ HasCompactSupport (labelDir v f) :=
  ⟨(hf.fderiv_right (by simp)).clm_apply contDiff_const,hc.fderiv_apply ℝ v⟩

theorem plane_rep_diff (hx : PlaneRep s x f) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (i : Fin 2) :
    PlaneRep (s-1) (partialOp s i x) (labelDir (Finite.xy (axes i)) f) := by
  obtain ⟨hd,hk⟩ := labelDir_smooth_compact hf hc (Finite.xy (axes i))
  obtain ⟨y,hy⟩ := plane_compact_coeff hd.continuous hk
  have he : represent (s-1) (partialOp s i x) = represent 0 y :=
    ((partial_exists s (axes i)).choose_spec x).trans
      (plane_rep_direction (axes i) (hf.of_le (by simp)) hc hx hy)
  obtain ⟨z,hz,hg⟩ := hy
  exact ⟨z,he.trans hz,hg⟩

end Dust.Spectral
