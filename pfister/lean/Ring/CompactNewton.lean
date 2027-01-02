import Ring.CompactChain
import Ring.CompactEstimate
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 280000

open Filter Topology
variable {s : ℝ}

def pulledNewton (hs : 3/2 < s-1) (u : Motion hs) (b : sourceSpace hs) :=
  physicalNewton (movingDensity (canonicalChart hs) u b.val.1) ∘ movedPoint (canonicalChart hs) u

theorem compact_newton (hs : 3/2 < s-1) (χ : FullCut) :
    ∃ A : Motion hs × sourceSpace hs → Coeff,
      (∀ b, ContDiffAt ℝ ∞ A (0,b)) ∧
      ∀ᶠ u in 𝓝 (0 : Motion hs), ∀ (b : sourceSpace hs) (p : Domain),
        sobolevEmbed (by linarith : 3/2 < s) (A (u,b)) p =
          ((χ.val p.ofLp * pulledNewton hs u b p.ofLp : ℝ) : ℂ) := by
  obtain ⟨G,hg,hG⟩ := compact_chain hs
  have ht : CompactEstimate hs s := by
    convert compact_estimate hs using 1
    ring
  obtain ⟨T,hT⟩ := ht χ
  let L := canonicalChart hs
  let K := (ContinuousLinearMap.id ℝ (Motion hs)).prodMap
    ((ContinuousLinearMap.fst ℝ _ _).comp (sourceSpace hs).subtypeL)
  refine ⟨fun z => T (movingNewton L (K z),G z),?_,?_⟩
  · intro b
    have hk : ContDiffAt ℝ ∞ K (0,b) := by unfold K; fun_prop
    have h := (movingNewton_smooth L b.val.1).comp (f := K) (0,b) hk
    exact T.contDiff.contDiffAt.comp _ (h.prodMk (hg b))
  filter_upwards [moving_physical L,hG] with u hu hv
  intro b p
  have hf : ContDiff ℝ 1 (pulledNewton hs u b) :=
    (hu b.val.1).1.comp (show ContDiff ℝ 1 (movedPoint L u) from contDiff_id.add (L.smooth u))
  have hm : CompactMatches hs (movingNewton L (K (u,b)), G (u,b)) (pulledNewton hs u b) :=
    ⟨hf,fun x => ((hu b.val.1).2 x).1,hv b⟩
  exact rep_value (hT _ _ hm) (by linarith) (χ.smooth.continuous.mul hf.continuous) p

end Dust.Spectral.Spatial
