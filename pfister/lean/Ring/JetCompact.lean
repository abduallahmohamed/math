import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
open scoped BoundedContinuousFunction
open Set Filter Topology Metric
namespace Dust.Spectral
variable {E K ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace K] [CompactSpace K]

lemma jet_compact_image (L : K → E →L[ℝ] ℝ) (hc : Continuous L)
    (J : E → C(K,ℝ)) (he : ∀ x k, J x k = L k x) :
    ∃ S : Set C(K,ℝ), IsCompact S ∧ ∀ x : E, ‖x‖ ≤ 1 → J x ∈ S := by
  let e := ContinuousMap.isometryEquivBoundedOfCompact K ℝ
  let A := (e ∘ J) '' {x : E | ‖x‖ ≤ 1}
  have heq (x : E) (k : K) : (e (J x)) k = L k x := he x k
  have hb := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨B,hB⟩ := hb
  have him : ∀ (f : K →ᵇ ℝ) (k : K), f ∈ A → f k ∈ closedBall (0:ℝ) B := by
    rintro _ k ⟨x,hx,rfl⟩
    rw [Function.comp_apply,heq,mem_closedBall,dist_zero_right]
    exact ((L k).le_opNorm x).trans ((mul_le_of_le_one_right (norm_nonneg _) hx).trans
      (hB k (mem_univ k)))
  have hcont : Equicontinuous ((↑) : A → K → ℝ) := by
    intro k
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    filter_upwards [hc.continuousAt.eventually (ball_mem_nhds (L k) hε)] with l hl
    rintro ⟨_,x,hx,rfl⟩
    change dist (e (J x) k) (e (J x) l) < ε
    rw [heq,heq,dist_eq_norm]
    have hh : ‖L k - L l‖ < ε := by rw [← dist_eq_norm,dist_comm]; exact hl
    exact lt_of_le_of_lt ((L k - L l).le_opNorm x)
      ((mul_le_of_le_one_right (norm_nonneg _) hx).trans_lt hh)
  have ha := BoundedContinuousFunction.arzela_ascoli _ (isCompact_closedBall _ _) A him hcont
  refine ⟨_,ha.image e.symm.continuous,fun x hx => ?_⟩
  exact ⟨e (J x),subset_closure ⟨x,hx,rfl⟩,e.symm_apply_apply _⟩

theorem jet_compact [Fintype ι] (L : ι → K → E →L[ℝ] ℝ) (hc : ∀ i, Continuous (L i)) :
    ∃ J : E →L[ℝ] (ι → C(K,ℝ)), IsCompactOperator J ∧ ∀ x i k, J x i k = L i k x := by
  let J : E →ₗ[ℝ] (ι → C(K,ℝ)) := {
    toFun := fun x i => ⟨fun k => L i k x, (hc i).clm_apply continuous_const⟩
    map_add' := by intro x y; ext i k; exact map_add (L i k) x y
    map_smul' := by intro c x; ext i k; exact map_smul (L i k) c x }
  choose S hS hmem using fun i => jet_compact_image (L i) (hc i) (fun x => J x i) (fun _ _ => rfl)
  have hk : IsCompactOperator J := by
    refine ⟨_,isCompact_univ_pi hS,?_⟩
    filter_upwards [closedBall_mem_nhds (0:E) zero_lt_one] with x hx
    exact fun i _ => hmem i x (by simpa [mem_closedBall] using hx)
  exact ⟨⟨J,hk.continuous⟩,hk,fun _ _ _ => rfl⟩

end Dust.Spectral
