import Ring.FrozenField
import Ring.SmallSlice
noncomputable section
open Dust.Finite Filter Topology
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 900000

abbrev FrozenData := ℝ × (Index → Index → ℝ)

def frozenData (δ : ℝ) (H : Metric) (p : Space) : FrozenData :=
  (δ,fun i j => δ^2 * H p i j)

variable {s ε r : ℝ} {hs : 3/2 < s-1} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {W : E → XY → XY}
    {δ τ : E → ℝ} {v : E → Motion hs} {φ : E → SourceArray hs r}

theorem SolvedTube.frozen_near
    (h : SolvedTube hs r ε x W δ τ v φ) (hd : Tendsto δ (𝓝 x) (𝓝 0))
    {U : Set FrozenData} (hu : U ∈ 𝓝 0) :
    ∀ᶠ y in 𝓝 x, ∀ p,
      frozenData (δ y) (physicalBranch hs r (v y) (φ y)) p ∈ U := by
  obtain ⟨η,hη,hball⟩ := Metric.mem_nhds_iff.mp hu
  filter_upwards [h.frozen_small hd hη,hd.eventually (Metric.ball_mem_nhds _ hη)] with y hy hd'
  intro p
  apply hball
  rw [Metric.mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff]
  refine ⟨by rw [dist_zero_right] at hd'; exact hd',?_⟩
  apply (pi_norm_lt_iff hη).mpr
  intro i
  apply (pi_norm_lt_iff hη).mpr
  intro j
  exact hy p i j

theorem SolvedTube.frozen_slice {P X : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (h : SolvedTube hs r ε x W δ τ v φ) (hd : Tendsto δ (𝓝 x) (𝓝 0))
    {F : (FrozenData × P) × X → X}
    (hf : ContDiffAt ℝ 1 F (0,0)) (hz : ∀ᶠ u in 𝓝 (0:X), F (0,u) = 0) :
    ∀ᶠ y in 𝓝 x, ∀ p, ∀ᶠ a in 𝓝 (0:P),
      ‖fderiv ℝ (fun u => F ((frozenData (δ y) (physicalBranch hs r (v y) (φ y)) p,a),u)) 0‖ < 1 := by
  have ht := small_slice hf hz
  rw [show (0 : FrozenData × P) = (0,0) from rfl,nhds_prod_eq] at ht
  obtain ⟨U,hU,V,hV,hUV⟩ := Filter.mem_prod_iff.mp ht
  filter_upwards [h.frozen_near hd hU] with y hy
  intro p
  filter_upwards [hV] with a ha
  exact hUV (Set.mk_mem_prod (hy p) ha)

end Dust.Spectral.Spatial
