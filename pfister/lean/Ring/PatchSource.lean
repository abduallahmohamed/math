import Ring.SourceRange
import Ring.SmoothClosedRange
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 280000

open Filter Topology
variable {s : ℝ}


variable {r : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem patch_source (hs : 3/2 < s-1) (hr : 1 ≤ r) :
    ∃ S : Pieces → weightedSource hs r,
      (∀ z f, Patch hs 4 r z f → sourceField (amplitude hs r (S z)) = f) ∧
      ∀ (g : E → Pieces) (x : E), ContDiffAt ℝ ∞ g x →
        (∀ᶠ y in 𝓝 x, ∃ f, Patch hs 4 r (g y) f) → ContDiffAt ℝ ∞ (S ∘ g) x := by
  classical
  obtain ⟨A,hA⟩ := patch_assemble hs hr
  obtain ⟨L,hL⟩ := source_inverse hs hr
  let J : Pieces →L[ℝ] Pieces := A.prod (.snd ℝ _ _)
  let M := realShell hs r
  let F : Pieces → M := fun z => if h : J z ∈ M then ⟨J z,h⟩ else 0
  have he (z f) (h : Patch hs 4 r z f) : (F z).val = J z := by
    have hm : J z ∈ M := by
      change (A z,z.2) ∈ realShell hs r
      refine ⟨?_,fun p => by simp [hA z f h]⟩
      intro j p hl hu
      change sobolevEmbed hs (z.2 j) p = (dyad r j)^4 • sobolevEmbed hs (A z) _
      rw [h.2 j p hl hu,hA z f h,WithLp.ofLp_smul,Complex.real_smul,rescale,Complex.ofReal_mul]
    simp [F,hm]
  refine ⟨L ∘ F,?_,?_⟩
  · intro z f h
    funext x
    apply Complex.ofReal_injective
    have ha : (L (F z)).val.1.val.2 = A z := congrArg Prod.fst ((hL (F z)).trans (he z f h))
    have hb := source_rep hs (L (F z)).val.1 (WithLp.toLp 2 x)
    rw [ha,hA z f h] at hb
    exact hb.symm
  intro g x hg hf
  have hfg : ContDiffAt ℝ ∞ (F ∘ g) x := by
    apply smooth_closed_range (realShell hs r).subtypeₗᵢ
    apply (J.contDiff.contDiffAt.comp x hg).congr_of_eventuallyEq
    filter_upwards [hf] with y hy
    exact he _ _ hy.choose_spec
  exact L.contDiff.contDiffAt.comp x hfg

end Dust.Spectral.Spatial
