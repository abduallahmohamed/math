import Ring.WordPath
noncomputable section
open Dust.Finite Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral
variable {E F V W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
set_option maxHeartbeats 800000

lemma word_step (L : E →L[ℝ] F) (M : V →L[ℝ] W) {H : E → V} {G : F → W}
    {X : XY → E} {Y B : XY → F} {R : XY → V} {T : XY → W} {x : XY}
    (v : XY) (b : E) (hx : DifferentiableAt ℝ X x)
    (he : L ∘ X =ᶠ[𝓝 x] Y) (hb : DifferentiableAt ℝ B x) (hb' : L b = B x)
    (hr : DifferentiableAt ℝ R x)
    (hh : ContDiffAt ℝ 2 H (X x)) (hg : ContDiffAt ℝ 2 G (L (X x)))
    (hc : G ∘ L =ᶠ[𝓝 (X x)] M ∘ H)
    (ht : ∀ᶠ y in 𝓝 x, T y = M (R y) + fderiv ℝ G (Y y) (B y)) :
    pathDir v T x = M (pathDir v R x +
      fderiv ℝ (fderiv ℝ H) (X x) (pathDir v X x) b) +
      fderiv ℝ G (Y x) (pathDir v B x) := by
  have hy : Y x = L (X x) := he.eq_of_nhds.symm
  have hy' := (L.hasFDerivAt.comp x hx.hasFDerivAt).congr_of_eventuallyEq he.symm
  have hd := (hg.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero
  rw [← hy] at hd
  have hf := ((M.hasFDerivAt.comp x hr.hasFDerivAt).add
    ((hd.hasFDerivAt.comp x hy').clm_apply hb.hasFDerivAt)).congr_of_eventuallyEq ht
  have hs := shift_hessian_compatible L M hg hh hc (pathDir v X x) b
  rw [hb'] at hs
  unfold pathDir at *
  rw [hf.fderiv,map_add,hy]
  simp only [add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,Function.comp_apply,hy,hs]
  abel

lemma word_hessian_regular {X B : XY → E} {H : E → V} (v : XY) (q : ℕ)
    (hx : ContDiffAt ℝ (↑(q+1 : ℕ)) X 0) (hb : ContDiffAt ℝ q B 0)
    (hh : ContDiffAt ℝ ∞ H (X 0)) :
    ContDiffAt ℝ q (fun x => fderiv ℝ (fderiv ℝ H) (X x) (pathDir v X x) (B x)) 0 := by
  have hd := (hh.fderiv_right (m:=∞) (by simp)).fderiv_right (m:=∞) (by simp)
  exact (((hd.of_le (show (q : WithTop ℕ∞) ≤ ∞ by simp)).comp 0
    (hx.of_le (by simp))).clm_apply (pathDir_regular v q hx)).clm_apply hb
end Dust.Spectral
