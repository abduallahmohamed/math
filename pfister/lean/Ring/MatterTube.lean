import Ring.MetricMatter
noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set
open scoped ContDiff
namespace Dust.RelMotion
set_option maxHeartbeats 1200000

def MatterRegion (δ R ε J : ℝ) (V : XY) (H : Tensor) : Prop :=
  ClockRegion δ R V H ∧ (perturbed δ H).det < 0 ∧ 0 < R ∧ 0 < ε ∧ 0 < J

theorem MatterRegion.regular {δ R ε J : ℝ} {V : XY} {H : Tensor}
    (hm : MatterRegion δ R ε J V H) (L : ℝ) :
    MassRegular (perturbed δ H) (gammaAt δ R L V H) R ε J :=
  ⟨hm.2.1,clock_pos hm.1.1 hm.1.2 _ _ _,hm.2.2.1,hm.2.2.2.1,hm.2.2.2.2⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma matter_region_near {δ R J : E → ℝ} {V : E → XY} {H : E → Tensor}
    {x : E} {ε : ℝ} (he : 0 < ε) (hd : ContDiffAt ℝ ∞ δ x)
    (hr : ContDiffAt ℝ ∞ R x) (hj : ContDiffAt ℝ ∞ J x)
    (hv : ContDiffAt ℝ ∞ V x) (hh : ∀ i j, ContDiffAt ℝ ∞ (fun p => H p i j) x)
    (hz : δ x = 0) (hp : 0 < R x) (hq : 0 < J x) :
    ∀ᶠ y in 𝓝 x, MatterRegion (δ y) (R y) ε (J y) (V y) (H y) := by
  have ht := tensor_det_smooth (perturbed_smooth hd hh)
  have hn : (perturbed (δ x) (H x)).det < 0 := by
    rw [hz,perturbed_zero,flat_det]
    norm_num
  filter_upwards [clock_region_near hd hr hv hh hz hp,ht.continuousAt.eventually (gt_mem_nhds hn),
    hr.continuousAt.eventually (lt_mem_nhds hp),hj.continuousAt.eventually (lt_mem_nhds hq)]
    with y hy ha hb hc using ⟨hy,ha,hb,he,hc⟩

theorem matter_tube {δ R J : E × XY → ℝ} {V : E × XY → XY} {H : E × XY → Tensor}
    {ε : ℝ} (he : 0 < ε) (x : E)
    (hs : ∀ a ∈ closedRegion 2, ContDiffAt ℝ ∞ δ (x,a) ∧ ContDiffAt ℝ ∞ R (x,a) ∧
      ContDiffAt ℝ ∞ J (x,a) ∧ ContDiffAt ℝ ∞ V (x,a) ∧
      (∀ i j, ContDiffAt ℝ ∞ (fun p => H p i j) (x,a)) ∧
      δ (x,a) = 0 ∧ 0 < R (x,a) ∧ 0 < J (x,a)) :
    ∀ᶠ z in 𝓝 x, ∀ a ∈ closedRegion 2,
      MatterRegion (δ (z,a)) (R (z,a)) ε (J (z,a)) (V (z,a)) (H (z,a)) := by
  let S := {p | MatterRegion (δ p) (R p) ε (J p) (V p) (H p)}
  have hu : ({x} : Set E) ×ˢ closedRegion 2 ⊆ interior S := by
    rintro ⟨y,a⟩ ⟨hy,ha⟩
    obtain rfl : y = x := hy
    obtain ⟨hd,hr,hj,hv,hh,hz,hp,hq⟩ := hs a ha
    exact mem_interior_iff_mem_nhds.mpr (matter_region_near he hd hr hj hv hh hz hp hq)
  obtain ⟨U,W,hU,_,hx,ha,h⟩ := generalized_tube_lemma isCompact_singleton
    (compact_closedRegion 2) isOpen_interior hu
  filter_upwards [hU.mem_nhds (hx (mem_singleton x))] with z hz
  exact fun a hd => interior_subset (h ⟨hz,ha hd⟩)
end Dust.RelMotion
