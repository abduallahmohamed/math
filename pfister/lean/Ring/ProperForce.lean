import Ring.ForceIntegral

noncomputable section
open Dust.Finite MeasureTheory
namespace Dust.Spectral
set_option maxHeartbeats 1500000

theorem proper_force {r : ℝ} (hr : 1 < r-1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {u : XY → XY} {x : Pair} {w : XY → ℝ}
      {a : Coeff} {ε : ℝ}, ShapeRep hr u x → ‖x‖ < δ →
      Represents hr a w → Function.support w ⊆ closedRegion (3/2) →
      0 < ε → ε < δ →
      let h : 1 < r := by linarith
      IntegralPair h u w (radialPart ε 1 0) (radialPart ε 0 1) ∧
      IntegralPair h u w (fun _ => flatX) (fun _ => flatZ) := by
  obtain ⟨d,hd,hD⟩ := disk_force hr
  obtain ⟨η,hη,hB⟩ := shape_bounds hr (1/2) (by norm_num)
  refine ⟨min η (min d (1/24)),by positivity,?_⟩
  intro u x w a ε hx hs hw hw' he he'
  have hc := shape_c1 hx
  have hb := hB hx hc (lt_min_iff.mp hs).1
  have h : LocalChart u ⟨1/2,by norm_num⟩ (closedRegion (3/2)) := by
    refine ⟨⟨hc,NNReal.coe_lt_coe.mp (by change (1:ℝ)/2 < (1:NNReal); norm_num),fun p => (hb p).2⟩,fun p _ => (hb p).1,?_⟩
    intro p hp
    change p.1^2+p.2^2 ≤ (3/2)^2 at hp
    linarith
  obtain ⟨hed,hee⟩ := lt_min_iff.mp (lt_min_iff.mp he').2
  obtain ⟨hR,hL⟩ := hD hx (lt_min_iff.mp (lt_min_iff.mp hs).2).1 hw hw' he hed
  exact ⟨integral_pair h hw.continuous
    (h.ring_sample he hee.le (by norm_num : (1:ℝ)^2+0^2 ≤ 1))
    (h.ring_sample he hee.le (by norm_num : (0:ℝ)^2+1^2 ≤ 1)) hR,
    integral_pair h hw.continuous h.log_sample.1 h.log_sample.2 hL⟩

end Dust.Spectral
