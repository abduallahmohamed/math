import Ring.MotionGain
import Ring.ArcChain

noncomputable section
open Dust.Finite Set
namespace Dust.Spectral
variable {f : XY → ℝ} {c : ℝ}

/-- Differentiate reflected data along a reflected direction. Relative
uniqueness on the closed disk includes labels on its boundary. -/
lemma labelDir_reflection {g : XY → ℝ} (v : XY) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hm : ∀ x ∈ closedRegion 2, f (x.1,-x.2) = c * g x) :
    ∀ x ∈ closedRegion 2, labelDir (v.1,-v.2) f (x.1,-x.2) = c * labelDir v g x := by
  let J := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-(ContinuousLinearMap.snd ℝ ℝ ℝ))
  have he : EqOn (f ∘ J) (fun y => c * g y) (closedRegion 2) := fun y hy => hm y hy
  intro x hx
  have h1 := ((hf.differentiable one_ne_zero (J x)).hasFDerivAt.comp x J.hasFDerivAt)
  have h2 := (hg.differentiable one_ne_zero x).hasFDerivAt.const_mul c
  have hu := (arc_uniqueDiff x hx).eq h1.hasFDerivWithinAt
    (h2.hasFDerivWithinAt.congr he (he hx))
  exact DFunLike.congr_fun hu v

lemma labelLap_reflection (hf : ContDiff ℝ 2 f)
    (hm : ∀ x ∈ closedRegion 2, f (x.1,-x.2) = c * f x) :
    ∀ x ∈ closedRegion 2, labelLap f (x.1,-x.2) = c * labelLap f x := by
  have hd (v : XY) : ContDiff ℝ 1 (labelDir v f) :=
    (hf.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hh (v : XY) := labelDir_reflection v (hd (v.1,-v.2)) (hd v)
    (labelDir_reflection v (hf.of_le (by norm_num)) (hf.of_le (by norm_num)) hm)
  have hn (v : XY) : labelDir (-v) (labelDir (-v) f) = labelDir v (labelDir v f) := by
    funext x
    unfold labelDir
    simp only [map_neg,fderiv_fun_neg,neg_apply,neg_neg]
  intro x hx
  have h1 := hh (1,0) x hx
  have h2 := hh (0,1) x hx
  simp only [neg_zero] at h1
  rw [show (((0,1):XY).1,-((0,1):XY).2) = -((0,1):XY) by ext <;> simp,hn] at h2
  rw [labelLap,labelLap,h1,h2,mul_add]

theorem labelLap_iter_reflection (k : ℕ) (hf : ContDiff ℝ (↑(2*k+2 : ℕ)) f)
    (hm : ∀ x ∈ closedRegion 2, f (x.1,-x.2) = c * f x) :
    ∀ x ∈ closedRegion 2, (labelLap^[k]) f (x.1,-x.2) = c * (labelLap^[k]) f x := by
  induction k generalizing f with
  | zero => exact hm
  | succ k ih =>
    have hl : ContDiff ℝ (↑(2*k+2 : ℕ)) (labelLap f) :=
      labelLap_diff (n := 2*k+2) (by rwa [show 2*k+2+2 = 2*(k+1)+2 by omega])
    have h2 : ContDiff ℝ 2 f := hf.of_le (by push_cast; exact le_add_self)
    rw [Function.iterate_succ_apply]
    exact ih hl (labelLap_reflection h2 hm)

theorem labelPair_reflection (k : ℕ) {U : XY → XY} (hf : ContDiff ℝ (↑(2*k+2 : ℕ)) U)
    (hm : ∀ x ∈ closedRegion 2, U (x.1,-x.2) = ((U x).1,-(U x).2)) :
    ∀ x ∈ closedRegion 2, labelPair k U (x.1,-x.2) =
      ((labelPair k U x).1,-(labelPair k U x).2) := by
  have h1 := labelLap_iter_reflection (c := 1) k hf.fst (fun x hx => by simp [hm x hx])
  have h2 := labelLap_iter_reflection (c := -1) k hf.snd (fun x hx => by simp [hm x hx])
  intro x hx
  exact Prod.ext (by simpa only [labelPair,one_mul] using h1 x hx)
    (by simpa only [labelPair,neg_one_mul] using h2 x hx)

end Dust.Spectral
