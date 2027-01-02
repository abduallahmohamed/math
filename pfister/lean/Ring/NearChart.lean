import Ring.FlatResidual

noncomputable section
open Dust.Finite Filter Topology
namespace Dust.Spectral
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

/-- Small graph displacements give valid charts for the full reference support,
using the minimum-norm extension without a spatial cutoff. -/
theorem near_chart {a : ℝ} (ha : 1 < a-2) :
    let h : 1 < a := by linarith
    ∀ᶠ z : motionGraph h × ℝ in 𝓝 0,
      ∃ k : NNReal, LocalChart (vectorValue h (positionPart h z)) k (closedRegion (3/2)) := by
  intro h
  have b : 1 < a-1 := by linarith
  obtain ⟨η,hη,hB⟩ := shape_bounds b (1/2) (by norm_num)
  have hs : ∀ᶠ z in 𝓝 0, ‖positionPart h z‖ < η :=
    (positionPart h).continuous.continuousAt.norm.eventually
      (gt_mem_nhds (by rwa [map_zero,norm_zero] : ‖positionPart h 0‖ < η))
  filter_upwards [hs] with z hz
  have hx := lift_shape b (positionPart h z,0)
  have hc := shape_c1 hx
  have hb := hB hx hc hz
  refine ⟨⟨1/2,by norm_num⟩,⟨⟨hc,?_,fun p => (hb p).2⟩,fun p _ => (hb p).1,?_⟩⟩
  · apply NNReal.coe_lt_coe.mp
    change (1:ℝ)/2 < ↑(1 : NNReal)
    norm_num
  · intro p hp
    change p.1^2+p.2^2 ≤ (3/2:ℝ)^2 at hp
    linarith

end Dust.Spectral
#print axioms Dust.Spectral.near_chart
