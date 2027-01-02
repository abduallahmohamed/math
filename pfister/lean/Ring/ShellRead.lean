import Ring.ShellGain
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 1400000

open Filter Topology
variable {s : ℝ}

theorem shell_read (hs : 3/2 < s) {χ : Cut band}
    (hχ : ∀ x, 3/4 ≤ radial x → radial x ≤ 5 → χ.val x = 1)
    {R : ℝ} {f : Space → ℝ} (hf : ContDiff ℝ 2 f) {a : Coeff}
    (h : LocalRep (s+2) a (χ.val * rescale 1 R f))
    (p : Domain) (hl : 1 ≤ radial p.ofLp) (hr : radial p.ofLp ≤ 4) :
    sobolevEmbed (by linarith : 3/2 < s+2) a p = (rescale 1 R f p.ofLp : ℂ) ∧
    ∀ i : Fin 3, sobolevEmbed (by linarith : 3/2 < s+2-1) (diff (s+2) i a) p =
      (rescale 2 R (partialD i.succ f) p.ofLp : ℂ) := by
  have hc : ContDiff ℝ 1 (χ.val * rescale 1 R f) :=
    (χ.smooth.of_le (by simp)).mul ((rescale_c2 1 R hf).of_le (by norm_num))
  have he : χ.val * rescale 1 R f =ᶠ[𝓝 p.ofLp] rescale 1 R f := by
    filter_upwards [(radial_cont.tendsto p.ofLp).eventually
      (Ioo_mem_nhds (by linarith : 3/4 < radial p.ofLp) (by linarith : radial p.ofLp < 5))]
      with x hx
    rw [Pi.mul_apply,hχ x hx.1.le hx.2.le,one_mul]
  constructor
  · rw [rep_value h _ hc.continuous,he.self_of_nhds]
  intro i
  have hd := rep_diff h hc χ.compact.mul_right i
  have hp : Continuous (partialD i.succ (χ.val * rescale 1 R f)) :=
    (hc.continuous_fderiv (by simp)).clm_apply continuous_const
  rw [rep_value hd _ hp,← rescale_partial 1 R (hf.differentiable (by norm_num)) i]
  simp only [partialD,he.fderiv_eq (𝕜 := ℝ)]

end Dust.Spectral.Spatial
