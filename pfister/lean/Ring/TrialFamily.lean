import Ring.TrialBounds
noncomputable section
open Dust.Finite Dust.Clock Dust.RelMotion Real Set Filter Topology
open scoped ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 1800000
variable {δ ε t : ℝ} {W V : XY → XY} {H : XY → Tensor} {f : Dust.Fields}

open MeasureTheory

theorem weak_trial (he : ε ∈ Ioc (0:ℝ) (1/24)) (ht : 0 < t)
    (hw : BaselineChart W) (hf : ∀ p, W (verticalFlip p) = verticalFlip (W p)) (M : ℝ) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ U : Metric, (∀ i j, ContDiff ℝ ∞ (fun x => U x i j)) →
      (∀ x i j, U x i j = U x j i) → AxialMetric U → (∀ x i j, |U x i j| ≤ M) →
      TrialData d ε t W U := by
  have hv := (sectionVelocity_smooth hw.smooth).continuous
  obtain ⟨N,hn⟩ := (compact_closedRegion 2).bddAbove_image
    (((hv.fst.pow 2).add (hv.snd.pow 2)).continuousOn)
  have hb (C e : ℝ) (h : 0 < e) : ∀ᶠ d in 𝓝[>] (0:ℝ), d^2 * C ≤ e := by
    have hc : Continuous (fun d : ℝ => d^2 * C) := by fun_prop
    have hl : (0:ℝ)^2 * C < e := by simpa
    exact ((hc.continuousAt.eventually (gt_mem_nhds hl)).mono
      (fun _ hh => hh.le)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hb M (1/8) (by norm_num),hb N (1/4) (by norm_num)]
    with d hd hm hv'
  intro U hu hs ha hm'
  exact bounded_trial hd he ht hw hf hu hs ha hm' (N:=N)
    (fun a h => hn (mem_image_of_mem _ h)) hm hv'

theorem candidate_branch :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ t W, NewtonSmooth ε t W ∧
      ∀ M : ℝ, ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ U : Metric,
      (∀ i j, ContDiff ℝ ∞ (fun x => U x i j)) →
      (∀ x i j, U x i j = U x j i) → AxialMetric U → (∀ x i j, |U x i j| ≤ M) →
      let F := candidate d ε t W U
      TrialData d ε t W U ∧ CurrentRegular F ∧ AxialFields F ∧
        (∀ x, F.continuity x = 0) ∧ (∫ x, restIntegrand F x) = π * d^2 ∧
        (MotionLaw d ε t W U → ∀ x ∈ F.support, ∀ i, F.acceleration i x = 0) := by
  filter_upwards [coordinate_branch univ univ_mem] with ε he
  obtain ⟨hi,z,_,_,_,_,_,_,_,_,W,hw,_,hn,hf⟩ := he
  refine ⟨z.2,W,hn,fun M => ?_⟩
  filter_upwards [weak_trial hi hn.2.2.2.1 hw hf M] with d hd
  intro U hu hs ha hm
  have h := hd U hu hs ha hm
  exact ⟨h,h.regular,h.symmetries,h.conservation,h.mass,fun eq => h.geodesic eq⟩
end Dust.Spectral
