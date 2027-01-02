import Ring.CompactGain
import Ring.InteriorData
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 280000

open Filter Topology
variable {s : ℝ}

abbrev CompactInput := spatialAmp × Vec
abbrev FullCut := Cut (Set.univ : Set Space)

structure CompactMatches (hs : 3/2 < s) (z : CompactInput) (f : Space → ℝ) : Prop where
  smooth : ContDiff ℝ 1 f
  value : ∀ x, z.1 x = (1 + radial x) * f x
  grad : ∀ (i : Fin 3) (p : Domain),
    sobolevEmbed hs (z.2 i) p = (partialD i.succ f p.ofLp : ℂ)

def CompactEstimate (hs : 3/2 < s) (t : ℝ) :=
  ∀ χ : FullCut, ∃ T : CompactInput →L[ℝ] Coeff,
    ∀ z f, CompactMatches hs z f → LocalRep t (T z) (χ.val * f)

theorem compact_start (hs : 3/2 < s) : CompactEstimate hs 0 := by
  intro χ
  let ψ := fun x => χ.val x * (1 + radial x)⁻¹
  have hp (x) : 0 < 1 + radial x := by unfold radial; positivity
  have hd : Continuous ψ := χ.smooth.continuous.mul
    ((continuous_const.add radial_cont).inv₀ fun x => (hp x).ne')
  have hc : HasCompactSupport ψ := χ.compact.mul_right
  obtain ⟨A,hA⟩ := cut_l2_exists hd hc
  refine ⟨A.comp (.fst ℝ _ _),fun z f hz => rep_zero ((hA z.1).trans (Eventually.of_forall ?_))⟩
  intro p
  simp only [ψ,hz.value,Pi.mul_apply,mul_assoc,inv_mul_cancel_left₀ (hp _).ne']

theorem compact_product (χ : FullCut) {f : Space → ℝ} (hf : ContDiff ℝ 1 f) (i : Fin 3) :
    partialD i.succ (χ.val * f) = (χ.der i).val * f + χ.val * partialD i.succ f := by
  funext x
  change partialD i.succ (χ.val * f) x =
    partialD i.succ χ.val x * f x + χ.val x * partialD i.succ f x
  simp only [partialD,fderiv_mul (χ.smooth.differentiable (by simp) x)
    (hf.differentiable one_ne_zero x),add_apply,smul_apply,smul_eq_mul]
  ring

end Dust.Spectral.Spatial
