import Ring.BranchRhs
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 280000

open Filter Topology
variable {s : ℝ}

variable {r : ℝ} {hs : 3/2 < s} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E}


theorem patch_matter {G : E → Space → Tensor} {V : E → Space → Dust.Vec}
    {D : E → Space → ℝ}
    (hg : ∀ i j, LocalPatch hs 0 r x (fun y p => G y p i j))
    (hv : ∀ i, LocalPatch hs 0 r x (fun y p => V y p i))
    (hd : LocalPatch hs 0 r x D) (i j : Index) :
    LocalPatch hs 0 r x (fun y p => RelMotion.matterRhs (G y p) (V y p) (D y p) i j) := by
  have hl (k) : LocalPatch hs 0 r x (fun y p => Dust.lower (G y p) (V y p) k) := by
    apply (LocalPatch.sum Finset.univ (fun l _ => (hg k l).mul (hv l))).congr
    filter_upwards with y
    funext p
    simp only [Finset.sum_apply,Pi.mul_apply,Dust.lower]
  have hh := (hg i j).scale (contDiffAt_const (c := (1/2:ℝ)))
  apply ((hd.scale (contDiffAt_const (c := -16*Real.pi))).mul
    (((hl i).mul (hl j)).add hh)).congr
  filter_upwards with y
  funext p
  simp only [Pi.mul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,RelMotion.matterRhs]
  ring

theorem patch_compact_core {f : E → Space → ℝ} (hf : LocalPatch hs 0 r x f)
    (hr : 1 ≤ r) (hz : ∀ᶠ y in 𝓝 x, ∀ p, r ≤ radial p → f y p = 0) :
    ∃ A : E → Coeff, ContDiffAt ℝ ∞ A x ∧ ∀ᶠ y in 𝓝 x,
      ∀ p : Domain, sobolevEmbed hs (A y) p = (f y p.ofLp : ℂ) := by
  obtain ⟨χ,hc,hz'⟩ := ball_cut (by linarith : 0 < r)
  obtain ⟨T,hT⟩ := cut_mul_exists hs χ.smooth χ.compact
  obtain ⟨A,ha,hA⟩ := hf
  refine ⟨fun y => T (A y).1,T.contDiff.contDiffAt.comp x ha.fst,?_⟩
  filter_upwards [hz,hA] with y hy he
  intro p
  rw [hT]
  rcases le_total (radial p.ofLp) r with h|h
  · rw [hc _ h,he.1 p (by linarith),Complex.ofReal_one,one_mul]
  rcases le_total (radial p.ofLp) (2*r) with h'|h'
  · rw [he.1 p h',hy _ h,Complex.ofReal_zero,mul_zero]
  rw [hz' _ h',hy _ h,Complex.ofReal_zero,zero_mul]

end Dust.Spectral.Spatial
