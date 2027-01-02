import Ring.HalfTurn

noncomputable section
open Dust.Finite Real
namespace Dust.Spectral

/-- Express the vacuum variational equation in the rotating frame. -/
theorem arc_rotate {f : ℝ → OrbitState} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt f (vacuumODE t (f t)) s t) :
    HasDerivWithinAt (fun x => radialA x (f x)) (radialP t (f t)) s t ∧
    HasDerivWithinAt (fun x => radialB x (f x)) (radialQ t (f t) - 2 * radialA t (f t)) s t ∧
    HasDerivWithinAt (fun x => radialP x (f x)) (2 * radialQ t (f t) - 2 * radialA t (f t)) s t ∧
    HasDerivWithinAt (fun x => radialQ x (f x)) 0 s t := by
  let X := ContinuousLinearMap.fst ℝ XY XY
  let V := ContinuousLinearMap.snd ℝ XY XY
  let U := ContinuousLinearMap.fst ℝ ℝ ℝ
  let W := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hx : HasDerivWithinAt (fun x => (f x).1.1) (f t).2.1 s t :=
    (U.comp X).hasFDerivAt.comp_hasDerivWithinAt t h
  have hy : HasDerivWithinAt (fun x => (f x).1.2) (f t).2.2 s t :=
    (W.comp X).hasFDerivAt.comp_hasDerivWithinAt t h
  have hu : HasDerivWithinAt (fun x => (f x).2.1)
      (2 * cos t * radialA t (f t) - (f t).1.1) s t :=
    (U.comp V).hasFDerivAt.comp_hasDerivWithinAt t h
  have hv : HasDerivWithinAt (fun x => (f x).2.2)
      (2 * sin t * radialA t (f t) - (f t).1.2) s t :=
    (W.comp V).hasFDerivAt.comp_hasDerivWithinAt t h
  have hc := (hasDerivAt_cos t).hasDerivWithinAt (s := s)
  have hs := (hasDerivAt_sin t).hasDerivWithinAt (s := s)
  have ha := (hc.mul hx).add (hs.mul hy)
  have hb := (hc.mul hy).sub (hs.mul hx)
  refine ⟨ha.congr_deriv ?_,hb.congr_deriv ?_,
    (((hc.mul hu).add (hs.mul hv)).add hb).congr_deriv ?_,
    (((hc.mul hv).sub (hs.mul hu)).add ha).congr_deriv ?_⟩
  · unfold radialP radialB
    ring
  · unfold radialQ radialA
    ring
  · unfold radialQ radialA
    linear_combination 2 * (cos t * (f t).1.1 + sin t * (f t).1.2) * sin_sq_add_cos_sq t
  · unfold radialA
    ring

end Dust.Spectral
