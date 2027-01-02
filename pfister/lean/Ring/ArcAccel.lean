import Ring.ArcCartesian

open Dust.Finite Dust.Spin Filter Topology
open scoped ContDiff
namespace Dust.Spectral

theorem arc_accel_smooth {Y : XY → XY} (hy : ContDiff ℝ ∞ Y) :
    ContDiff ℝ ∞ (turnAccel Y) := by
  have hd {f : XY → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (turnD f) :=
    (hf.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_snd.neg.prodMk contDiff_fst)
  exact (hd (hd hy.fst)).prodMk (hd (hd hy.snd))

lemma arc_accel_eq {Y Z : XY → XY} {x : XY} (he : Y =ᶠ[𝓝 x] Z) :
    turnAccel Y x = turnAccel Z x := by
  have hd {f g : XY → ℝ} (h : f =ᶠ[𝓝 x] g) : turnD f =ᶠ[𝓝 x] turnD g := by
    filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
    unfold turnD
    rw [hy]
  exact Prod.ext (hd (hd (he.fun_comp Prod.fst))).eq_of_nhds
    (hd (hd (he.fun_comp Prod.snd))).eq_of_nhds

lemma arc_accel_id (x : XY) : turnAccel id x = -x := by
  have h₁ : turnD Prod.fst = fun y => -y.2 := by
    funext y
    rw [turnD,fderiv_fst]
    rfl
  have h₂ : turnD Prod.snd = Prod.fst := by
    funext y
    rw [turnD,fderiv_snd]
    rfl
  change (turnD (turnD Prod.fst) x,turnD (turnD Prod.snd) x) = -x
  rw [h₁,h₂,h₁,turnD,fderiv_fun_neg,fderiv_snd]
  rfl

end Dust.Spectral
