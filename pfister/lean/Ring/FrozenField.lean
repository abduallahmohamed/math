import Ring.ZoomTube
noncomputable section
open Dust.Finite Filter Topology
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 850000

theorem SolvedTube.frozen_small {s ε r : ℝ} {hs : 3/2 < s-1} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {W : E → XY → XY}
    {δ τ : E → ℝ} {v : E → Motion hs} {φ : E → SourceArray hs r}
    (h : SolvedTube hs r ε x W δ τ v φ) (hd : Tendsto δ (𝓝 x) (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ y in 𝓝 x, ∀ p i j, |δ y ^ 2 * physicalBranch hs r (v y) (φ y) p i j| < η := by
  let L := canonicalChart hs
  let b := fun y i j => amplitude hs r (φ y i j)
  have hv : Tendsto v (𝓝 x) (𝓝 0) := h.motion.2.1 ▸ h.motion.1.continuousAt.tendsto
  have ht (i j : Index) : Tendsto (fun y => δ y ^ 2 *
      ‖movingNewton L (v y,b y i j)‖) (𝓝 x) (𝓝 0) := by
    have hb : Tendsto (fun y => b y i j) (𝓝 x) (𝓝 (b x i j)) :=
      ((amplitude hs r).continuous.tendsto _).comp
        (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h.smooth.continuousAt.tendsto i) j)
    have hm := (movingNewton_smooth L (b x i j)).continuousAt.tendsto.comp
      (hv.prodMk_nhds hb)
    simpa only [zero_pow (by norm_num : 2 ≠ 0),zero_mul,Function.comp_def] using
      (hd.pow 2).mul hm.norm
  have hu := eventually_all.mpr fun i => eventually_all.mpr fun j =>
    (ht i j).eventually (gt_mem_nhds hη)
  filter_upwards [hu,hv.eventually (moving_physical L),hv.eventually (moved_regular L)]
    with y hy hm hr
  intro p i j
  obtain ⟨q,rfl⟩ := hr.1.surjective p
  let f := physicalNewton (movingDensity L (v y) (b y i j))
  change |δ y ^ 2 * f (movedPoint L (v y) q)| < η
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
  apply lt_of_le_of_lt _ (hy i j)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hn := (movingNewton L (v y,b y i j)).norm_coe_le_norm q
  rw [Real.norm_eq_abs,((hm (b y i j)).2 q).1,abs_mul] at hn
  exact (le_mul_of_one_le_left (abs_nonneg _) ((show 1 ≤ 1 + radial q from
    le_add_of_nonneg_right (radius_nn q)).trans (le_abs_self _))).trans hn

end Dust.Spectral.Spatial
