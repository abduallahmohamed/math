import Ring.StrongCertificate

noncomputable section
open Dust.Finite Filter Topology
namespace Dust.Spectral.StrongChart

/-- One threshold works for every chart at this regularity and reconstruction order. -/
theorem small_budget {r : ℝ} (hr : 1 < r-1) (n : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {u : XY → XY} {ε : ℝ} (C : StrongChart hr u ε),
      ‖C.a‖ < δ → ‖C.b‖ < δ → ‖C.c‖ < δ → ‖C.d‖ < δ → ‖C.e‖ < δ →
      ‖(qAction n r).op‖ * C.budget < 1 := by
  let f := fun p : Coeff × Coeff × Coeff × Coeff × Coeff =>
    ‖(qAction n r).op‖ * (columnCost hr p.1 p.2.2.1 + columnCost hr p.2.1 p.2.2.2.1 +
      ‖strongMul hr‖ * ‖p.2.2.2.2‖ * ‖down r‖)
  have hf : Continuous f := by unfold f columnCost; fun_prop
  have h := hf.continuousAt (x := 0) |>.eventually
    (gt_mem_nhds (show f 0 < 1 by simp [f,columnCost]))
  obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨δ,hδ,?_⟩
  intro u ε C ha hb' hc hd he
  apply hb (y := (C.a,C.b,C.c,C.d,C.e))
  simp only [dist_zero_right,Prod.norm_def,max_lt_iff]
  exact ⟨ha,hb',hc,hd,he⟩

end Dust.Spectral.StrongChart
