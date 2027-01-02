import Ring.Cloud
noncomputable section
open Set Dust.Finite Filter Topology
open scoped ContDiff
namespace Dust.Spectral
variable {K : Type} [TopologicalSpace K] [CompactSpace K]

theorem along_bound {f g : XY → Coeff} (hf : ContDiffOn ℝ ∞ f sourceOpen)
    (hg : ContDiffOn ℝ ∞ g sourceOpen) {δ : ℝ} (hd : 0 < δ)
    (hb : ∀ y ∈ sourceOpen, ‖f y - g y‖ < δ ∧ ‖fderiv ℝ f y - fderiv ℝ g y‖ < δ)
    {u : C(K,XY)} (hu : u ∈ positions K) :
    ‖along hf.continuousOn u - along hg.continuousOn u‖ ≤ δ ∧
    ‖fderiv ℝ (along hf.continuousOn) u - fderiv ℝ (along hg.continuousOn) u‖ ≤ δ := by
  constructor
  · rw [ContinuousMap.norm_le _ hd.le]
    intro k
    rw [sub_apply,along_apply _ hu,along_apply _ hu]
    exact (hb _ (hu (mem_univ k))).1.le
  rw [(along_deriv hf hu).fderiv,(along_deriv hg hu).fderiv,← map_sub]
  apply ContinuousLinearMap.opNorm_le_bound _ hd.le
  intro v
  refine (labelApply_bound _ _ v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [ContinuousMap.norm_le _ hd.le]
  intro k
  rw [sub_apply,along_apply _ hu,along_apply _ hu]
  exact (hb _ (hu (mem_univ k))).2.le

theorem along_uniform {a b t : ℝ} {n : ℕ} (hu : a^2+b^2 ≤ 1)
    (ht : 1 < t) (hn : t ≤ 2*n) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ hr : e ∈ Ioc (0:ℝ) (1/24), ∀ u ∈ positions K,
      let F := along ((regular_profile (radialGood a b hr)).lift_cont hn)
      let G := along ((regular_profile (flatGood a b)).lift_cont hn)
      ‖F u - G u‖ ≤ δ ∧ ‖fderiv ℝ F u - fderiv ℝ G u‖ ≤ δ := by
  filter_upwards [source_uniform hu ht hn hd] with e he
  intro hr u h
  exact along_bound ((regular_profile (radialGood a b hr)).lift_smooth ht hn)
    ((regular_profile (flatGood a b)).lift_smooth ht hn) hd (he hr) h
end Dust.Spectral
