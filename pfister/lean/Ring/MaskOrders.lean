import Ring.AngleUniform
import Ring.BandExtension

open Dust.Finite Real Set Filter Topology
open scoped ContDiff
noncomputable section
namespace Dust.Spectral

def masked (f : XY × XY → ℝ) (r : XY × XY) := bandMask r.1 * f r

lemma masked_eq {p : XY × XY} (hp : p ∉ maskPairs) (hs : p.2 ∈ closedRegion 2)
    (f g : XY × XY → ℝ) : masked f =ᶠ[𝓝 p] masked g := by
  have hc : Continuous (fun r : XY × XY => r.1.1^2 + r.1.2^2) := by fun_prop
  by_cases h : p.1.1^2 + p.1.2^2 < 9/2
  · filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h)] with r hr
    simp [masked, bandMask, smoothTransition.zero_of_nonpos
      (by linarith : 2*(r.1.1^2+r.1.2^2)-9 ≤ 0)]
  have h' : 9 < p.1.1^2+p.1.2^2 := lt_of_not_ge fun hu => hp ⟨⟨le_of_not_gt h,hu⟩,hs⟩
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h')] with r hr
  simp [masked, bandMask, smoothTransition.zero_of_nonpos
    (by linarith : 9-(r.1.1^2+r.1.2^2) ≤ 0)]

theorem masked_orders {a b : ℝ} (hu : a^2+b^2 ≤ 1) (n : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ p : XY × XY, p.2 ∈ closedRegion 2 →
      ‖iteratedFDeriv ℝ n (masked (fun r => sample id (radialPart e a b) r.2 r.1)) p -
        iteratedFDeriv ℝ n (masked (flatPair a b)) p‖ < δ := by
  filter_upwards [weighted_uniform (fun r => bandMask r.1)
    (bandMask_smooth.comp contDiff_fst) hu n hδ] with e he
  intro p hs
  by_cases hp : p ∈ maskPairs
  · exact he p hp
  rw [((masked_eq hp hs _ (flatPair a b)).iteratedFDeriv ℝ n).eq_of_nhds, sub_self, norm_zero]
  exact hδ

end Dust.Spectral
