import Ring.AngularMean
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

noncomputable section
open Dust.Finite Dust.Spin
namespace Dust.Spectral

variable {f : XY → ℝ}

def labelDir (v : XY) (f : XY → ℝ) (p : XY) := fderiv ℝ f p v

def labelLap (f : XY → ℝ) (p : XY) :=
  labelDir (1,0) (labelDir (1,0) f) p + labelDir (0,1) (labelDir (0,1) f) p

lemma labelDir_diff (v : XY) {n : ℕ} (hf : ContDiff ℝ (↑(n+1 : ℕ)) f) :
    ContDiff ℝ n (labelDir v f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

lemma turn_diff {n : ℕ} (hf : ContDiff ℝ (↑(n+1 : ℕ)) f) :
    ContDiff ℝ n (turnD f) :=
  (hf.fderiv_right (by simp)).clm_apply (contDiff_snd.neg.prodMk contDiff_fst)

lemma labelLap_diff {n : ℕ} (hf : ContDiff ℝ (↑(n+2 : ℕ)) f) :
    ContDiff ℝ n (labelLap f) :=
  (labelDir_diff _ (labelDir_diff _ hf)).add (labelDir_diff _ (labelDir_diff _ hf))

lemma labelDir_comm (hf : ContDiff ℝ 2 f) (v w : XY) :
    labelDir v (labelDir w f) = labelDir w (labelDir v f) := by
  funext p
  have hd := ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero p).hasFDerivAt
  have hs := hf.contDiffAt.isSymmSndFDerivAt (x := p) (by simp) v w
  unfold labelDir
  rw [(hd.clm_apply (hasFDerivAt_const w p)).fderiv,
    (hd.clm_apply (hasFDerivAt_const v p)).fderiv]
  simp [hs]

lemma labelDir_turn (hf : ContDiff ℝ 2 f) (v : XY) :
    labelDir v (turnD f) = fun p => turnD (labelDir v f) p + labelDir (-v.2,v.1) f p := by
  funext p
  have hd := ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero p).hasFDerivAt
  have hs := hf.contDiffAt.isSymmSndFDerivAt (x := p) (by simp) v (-p.2,p.1)
  unfold labelDir turnD
  erw [(hd.clm_apply (hasFDerivAt_snd.neg.prodMk hasFDerivAt_fst)).fderiv, (hd.clm_apply (hasFDerivAt_const v p)).fderiv]
  simp [hs,add_comm]

lemma labelDir_twice_turn (hf : ContDiff ℝ 3 f) (v : XY) (p : XY) :
    labelDir v (labelDir v (turnD f)) p = turnD (labelDir v (labelDir v f)) p +
      2 * labelDir (-v.2,v.1) (labelDir v f) p := by
  have h : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have h' (w : XY) : ContDiff ℝ 2 (labelDir w f) :=
    (hf.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hd : DifferentiableAt ℝ (turnD (labelDir v f)) p :=
    (turn_diff (n := 1) (by simpa using h' v)).differentiable (by simp) p
  have he : DifferentiableAt ℝ (labelDir (-v.2,v.1) f) p :=
    (h' _).differentiable (by norm_num) p
  rw [labelDir_turn h]
  change fderiv ℝ _ p v = _
  rw [fderiv_fun_add hd he]
  change labelDir v (turnD (labelDir v f)) p + labelDir v (labelDir (-v.2,v.1) f) p = _
  rw [labelDir_turn (h' v),labelDir_comm h v (-v.2,v.1)]
  ring

/-- The two mixed partials introduced by angular differentiation cancel. -/
theorem labelLap_turn (hf : ContDiff ℝ 3 f) : labelLap (turnD f) = turnD (labelLap f) := by
  funext p
  have hd (v : XY) : DifferentiableAt ℝ (labelDir v (labelDir v f)) p := by
    have h : ContDiff ℝ 1 (labelDir v (labelDir v f)) :=
      ((hf.fderiv_right (m := 2) (by norm_num)).clm_apply
        contDiff_const).fderiv_right (by norm_num) |>.clm_apply contDiff_const
    exact h.differentiable one_ne_zero p
  unfold labelLap
  rw [labelDir_twice_turn hf,labelDir_twice_turn hf]
  have hs := labelDir_comm (hf.of_le (by norm_num)) (1,0) (0,1)
  have hn (g : XY → ℝ) : labelDir (-1,0) g p = -labelDir (1,0) g p := by
    rw [labelDir,show ((-1,0) : XY) = -((1,0) : XY) by ext <;> simp,map_neg]
    rfl
  simp only [neg_zero,hn,hs]
  unfold turnD
  rw [fderiv_fun_add (hd (1,0)) (hd (0,1)),add_apply]
  ring

theorem labelLap_iter_turn (k : ℕ) (hf : ContDiff ℝ (↑(2*k+1 : ℕ)) f) :
    (labelLap^[k]) (turnD f) = turnD ((labelLap^[k]) f) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    have hl : ContDiff ℝ (↑(2*k+1 : ℕ)) (labelLap f) :=
      labelLap_diff (n := 2*k+1) (by rwa [show 2*k+1+2 = 2*(k+1)+1 by omega])
    have h3 : ContDiff ℝ 3 f := hf.of_le (by exact_mod_cast (show 3 ≤ 2*(k+1)+1 by omega))
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,labelLap_turn h3,ih hl]

theorem labelLap_iter_turn₂ (k : ℕ) (hf : ContDiff ℝ (↑(2*k+2 : ℕ)) f) :
    (labelLap^[k]) (turnD (turnD f)) = turnD (turnD ((labelLap^[k]) f)) := by
  have h : ContDiff ℝ (↑(2*k+1 : ℕ)) f := hf.of_le (by gcongr; omega)
  rw [labelLap_iter_turn k (turn_diff hf),labelLap_iter_turn k h]

end Dust.Spectral
