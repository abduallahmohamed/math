import Ring.ForceCertificate

noncomputable section
open Dust.Finite MeasureTheory Filter Topology
namespace Dust.Spectral
set_option maxHeartbeats 1500000

/-- Simultaneous regularity for the finite ring and the logarithmic limit. -/
theorem force_neighborhood {r : ℝ} (hr : 1 < r-1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {u : XY → XY} {k : NNReal} {s : Set XY} {w : XY → ℝ}
      {W ε : ℝ} {x : Pair},
      LocalChart u k s → (k:ℝ) < δ → ShapeRep hr u x → ‖x‖ < δ →
      MeasurableSet s → Measurable w → IntegrableOn w s →
      0 ≤ W → (∀ p ∈ s, ‖w p‖ ≤ W) → 0 < ε → ε < δ →
      (∃ a, Represents hr a (s.indicator w)) →
      let E := signedField u s w
      (ActiveBand hr u (E (radialPart ε 1 0)) (E (radialPart ε 0 1)) →
        RegularPair r u (E (radialPart ε 1 0)) (E (radialPart ε 0 1))) ∧
      (ActiveBand hr u (E (fun _ => flatX)) (E (fun _ => flatZ)) →
        RegularPair r u (E (fun _ => flatX)) (E (fun _ => flatZ))) := by
  obtain ⟨n,hn⟩ := exists_nat_gt r
  obtain ⟨a,ha,hA⟩ := Metric.eventually_nhds_iff.mp (regular_near hr n)
  obtain ⟨b,hb,hB⟩ := small_cost n
  refine ⟨min a (min b (1/24)),by positivity,?_⟩
  intro u k s w W ε x h hk hx hsmall hs hw hi hW hw' he he' hd
  obtain ⟨ea,eb,ec⟩ := show ε < a ∧ ε < b ∧ ε < 1/24 by simpa only [lt_min_iff] using he'
  have xa := (lt_min_iff.mp hsmall).1
  have kb := (lt_min_iff.mp (lt_min_iff.mp hk).2).1
  have hl := localized_lifts (by linarith : 0 ≤ r) (n := n) (by linarith)
    h hs hw hi hW hw' he ec.le (hB k ε k.coe_nonneg kb he.le eb)
  have hq : dist ((ε,x) : Shape) 0 < a := by
    rw [dist_zero_right,Prod.norm_def,Real.norm_of_nonneg he.le]
    exact max_lt ea xa
  have h0 : dist ((0,x) : Shape) 0 < a := by
    rw [dist_zero_right,Prod.norm_def,norm_zero]
    exact max_lt ha xa
  exact ⟨hA hq h hs hx he.le ec.le hl.1 hd,
    hA h0 h hs hx le_rfl (by norm_num) hl.2 hd⟩

end Dust.Spectral
