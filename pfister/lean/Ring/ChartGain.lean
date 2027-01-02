import Ring.ChartOperator

noncomputable section
open Dust.Finite Filter Topology
namespace Dust.Spectral

theorem small_cost (n : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ k ε : ℝ, 0 ≤ k → k < δ → 0 ≤ ε → ε < δ →
      ‖(qAction n 0).op‖ * cost k ε < 1 := by
  have hc : Continuous (fun p : ℝ × ℝ => ‖(qAction n 0).op‖ * cost p.1 p.2) := by
    unfold cost
    fun_prop
  have he := hc.continuousAt (x := (0:ℝ × ℝ)) |>.eventually
    (gt_mem_nhds (show ‖(qAction n 0).op‖ * cost (0:ℝ × ℝ).1 (0:ℝ × ℝ).2 < 1 by simp [cost]))
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨δ,hδ,fun k ε hk hk' he he' => h (y := (k,ε)) ?_⟩
  rw [dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg hk,abs_of_nonneg he]
  exact max_lt hk' he'

/-- Uniform weak contraction for the true adjugate and radial terms. -/
theorem weak_contraction (n : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {u : XY → XY} {s : Set XY} {k : NNReal} {ε : ℝ},
      LocalChart u k s → (k:ℝ) < δ → 0 ≤ ε → ε < δ →
      ∃ M D : Op, FluxActs u M ∧ DriftActs u ε D ∧
        ‖(qAction n 0).op‖ * ‖weakOp M D‖ < 1 := by
  obtain ⟨δ,hδ,hc⟩ := small_cost n
  refine ⟨min δ (1/24),by positivity,?_⟩
  intro u s k ε h hk he he'
  obtain ⟨M,D,hm,hd,hb⟩ := weak_chart h he (lt_min_iff.mp he').2.le
  exact ⟨M,D,hm,hd,(mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans_lt
    (hc k ε k.coe_nonneg (lt_min_iff.mp hk).1 he (lt_min_iff.mp he').1)⟩

end Dust.Spectral
#print axioms Dust.Spectral.weak_contraction
