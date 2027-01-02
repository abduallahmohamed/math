import Ring.ShellRead
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 300000

open Filter Topology
variable {s : ℝ}

theorem shell_second (hs : 3/2 < s) {χ : Cut band}
    (hχ : ∀ x, 3/4 ≤ radial x → radial x ≤ 5 → χ.val x = 1)
    {R : ℝ} {f : Space → ℝ} (hf : ContDiff ℝ 2 f) {a : Coeff}
    (h : LocalRep (s+2) a (χ.val * rescale 1 R f))
    (p : Domain) (hl : 1 ≤ radial p.ofLp) (hr : radial p.ofLp ≤ 4) (i j : Fin 3) :
    sobolevEmbed (by linarith : 3/2 < s+2-1-1)
      (diff (s+2-1) j (diff (s+2) i a)) p =
      (rescale 3 R (partialD j.succ (partialD i.succ f)) p.ofLp : ℂ) := by
  have hc : ContDiff ℝ 2 (χ.val * rescale 1 R f) :=
    (χ.smooth.of_le (by simp)).mul (rescale_c2 1 R hf)
  have he : χ.val * rescale 1 R f =ᶠ[𝓝 p.ofLp] rescale 1 R f := by
    filter_upwards [(radial_cont.tendsto p.ofLp).eventually
      (Ioo_mem_nhds (by linarith : 3/4 < radial p.ofLp) (by linarith : radial p.ofLp < 5))]
      with x hx
    rw [Pi.mul_apply,hχ x hx.1.le hx.2.le,one_mul]
  have hg : ContDiff ℝ 1 (partialD i.succ (χ.val * rescale 1 R f)) :=
    (hc.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hk : HasCompactSupport (χ.val * rescale 1 R f) := χ.compact.mul_right
  have hd := rep_diff (rep_diff h (hc.of_le (by norm_num)) hk i) hg (hk.fderiv_apply ℝ _) j
  have hp : Continuous (partialD j.succ (partialD i.succ (χ.val * rescale 1 R f))) :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have hi : ContDiff ℝ 1 (partialD i.succ f) :=
    (hf.fderiv_right (by norm_num)).clm_apply contDiff_const
  rw [rep_value hd _ hp,← rescale_partial 2 R (hi.differentiable one_ne_zero) j,
    ← rescale_partial 1 R (hf.differentiable (by norm_num)) i]
  have h1 : partialD i.succ (χ.val * rescale 1 R f) =ᶠ[𝓝 p.ofLp]
      partialD i.succ (rescale 1 R f) := by
    filter_upwards [he.fderiv (𝕜 := ℝ)] with x hx
    rw [partialD,partialD,hx]
  rw [partialD,h1.fderiv_eq]
  rfl

end Dust.Spectral.Spatial
