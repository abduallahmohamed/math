import Ring.InteriorCut
import Ring.SpatialLocalRep
import Ring.SpatialCutL2
import Ring.SpatialCutMul
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 1400000

open Filter Topology
variable {U : Set Space} {s r : ℝ} {hs : 3/2 < s}

abbrev Interior := spatialAmp × (Fin 3 → spatialAmp) × Coeff

structure InteriorData (U : Set Space) (hs : 3/2 < s) (z : Interior) (f : Space → ℝ) : Prop where
  smooth : ContDiff ℝ 2 f
  value : ∀ x ∈ U, z.1 x = f x
  grad : ∀ i : Fin 3, ∀ x ∈ U, z.2.1 i x = partialD i.succ f x
  src : ∀ p : Domain, p.ofLp ∈ U → sobolevEmbed hs z.2.2 p = (spaceLap f p.ofLp : ℂ)

abbrev Action := (Space → ℝ) → Space → ℝ
def Controls (U : Set Space) (hs : 3/2 < s) (r : ℝ) (F : Action) :=
  ∃ T : Interior →L[ℝ] Coeff, ∀ z f, InteriorData U hs z f → LocalRep r (T z) (F f)

def Estimate (U : Set Space) (hs : 3/2 < s) (r : ℝ) :=
  ∀ χ : Cut U, Controls U hs r (fun f => χ.val * f)

theorem controls_amp (χ : Cut U) (L : Interior →L[ℝ] spatialAmp) (F : Action)
    (h : ∀ z f, InteriorData U hs z f → ∀ x ∈ U, L z x = F f x) :
    Controls U hs 0 (fun f => χ.val * F f) := by
  obtain ⟨T,ht⟩ := cut_l2_exists χ.smooth.continuous χ.compact
  refine ⟨T.comp L,fun z f hz => rep_zero ((ht (L z)).trans (Eventually.of_forall ?_))⟩
  intro p
  by_cases hp : p.ofLp ∈ U
  · simp only [Pi.mul_apply,h z f hz _ hp]
  · simp [χ.zero hp]

theorem estimate_zero (U : Set Space) (hs : 3/2 < s) : Estimate U hs 0 :=
  fun χ => controls_amp χ (.fst ℝ _ _) id fun _ _ hz => hz.value

theorem controls_grad (χ : Cut U) (hs : 3/2 < s) (i : Fin 3) :
    Controls U hs 0 (fun f => χ.val * partialD i.succ f) :=
  controls_amp χ ((ContinuousLinearMap.proj i : (Fin 3 → spatialAmp) →L[ℝ] spatialAmp).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp (.snd ℝ _ _))) (partialD i.succ)
      fun _ _ hz => hz.grad i

theorem controls_src (χ : Cut U) (hs : 3/2 < s) :
    Controls U hs s (fun f => χ.val * spaceLap f) := by
  obtain ⟨T,ht⟩ := cut_mul_exists hs χ.smooth χ.compact
  refine ⟨T.comp ((ContinuousLinearMap.snd ℝ _ _).comp (.snd ℝ _ _)),fun z f hz =>
    rep_embed hs fun p => ?_⟩
  change sobolevEmbed hs (T z.2.2) p = _
  simp only [ht,Pi.mul_apply,Complex.ofReal_mul]
  by_cases hp : p.ofLp ∈ U
  · rw [hz.src p hp]
  · simp [χ.zero hp]

end Dust.Spectral.Spatial
