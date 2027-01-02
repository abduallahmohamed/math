import Ring.JetRestrict
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith

noncomputable section
open Filter Topology Metric Set
namespace Dust

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Frozen inverse iteration. The inverse is taken only at the reference state. -/
theorem persist_zero (A : E ≃L[ℝ] F) (f : E → F) (a : E) {r δ : ℝ} (hr : 0 < r)
    (hd : ∀ x ∈ closedBall a r, DifferentiableAt ℝ f x)
    (hb : ∀ x ∈ closedBall a r, ‖fderiv ℝ f x - A.toContinuousLinearMap‖ ≤ δ)
    (hk : ‖A.symm.toContinuousLinearMap‖ * δ ≤ 1 / 2)
    (he : ‖A.symm (f a)‖ ≤ r / 2) :
    ∃! x, x ∈ closedBall a r ∧ f x = 0 := by
  let g : E → E := fun x => x - A.symm (f x)
  have hl : ∀ x ∈ closedBall a r, ∀ y ∈ closedBall a r, dist (g x) (g y) ≤ (1/2:ℝ) * dist x y := by
    intro x hx y hy
    have hm := (convex_closedBall a r).norm_image_sub_le_of_norm_fderiv_le' hd hb hy hx
    have hi : A.symm (f x - f y - A (x - y)) = g y - g x := by
      simp only [map_sub, A.symm_apply_apply, g]
      abel
    rw [dist_comm,dist_eq_norm, ← hi,dist_eq_norm]
    refine (A.symm.toContinuousLinearMap.le_opNorm _).trans ?_
    refine (mul_le_mul_of_nonneg_left hm (norm_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hk (norm_nonneg _)
  have ha := mem_closedBall_self (x := a) hr.le
  have hs : MapsTo g (closedBall a r) (closedBall a r) := by
    intro x hx
    have ht : dist (g a) a ≤ r / 2 := by
      simpa [dist_eq_norm, g] using he
    rw [mem_closedBall]
    linarith [dist_triangle (g x) (g a) a, hl x hx a ha,mem_closedBall.mp hx]
  let k : NNReal := ⟨1/2, by norm_num⟩
  have hc : ContractingWith k (hs.restrict g _ _) :=
    ⟨by change (1/2:ℝ) < 1; norm_num, LipschitzWith.of_dist_le_mul
      (fun x y => hl x x.property y y.property)⟩
  obtain ⟨x,hx,hg,_⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete
    hs hc ha (edist_ne_top _ _)
  change g x = x at hg
  refine ⟨x, ⟨hx, ?_⟩, ?_⟩
  · simpa [g] using hg
  · intro y hy
    have hgy : g y = y := by simp [g, hy.2]
    have hz := hl y hy.1 x hx
    rw [hgy,hg] at hz
    exact dist_le_zero.mp (by linarith)
end Dust

namespace Dust.Spectral
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Every neighborhood contains a fixed closed ball on which every sufficiently
thin equation has a unique zero with invertible derivative. No regularity in
thickness is required beyond the convergence of values and state derivatives. -/
theorem RestrictedJetLimit.persist {f : ThinIndex → E → F} {g : E → F} {a : E}
    (h : RestrictedJetLimit f g a)
    (hd : ∃ t ∈ 𝓝 a, ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ he : e ∈ Ioc (0:ℝ) (1/24),
      ∀ y ∈ t, DifferentiableAt ℝ (f ⟨e,he⟩) y)
    (hc : ContDiffAt ℝ 1 g a) (hz : g a = 0) (hi : (fderiv ℝ g a).IsInvertible)
    {u : Set E} (hu : u ∈ 𝓝 a) :
    ∃ r : ℝ, 0 < r ∧ closedBall a r ⊆ u ∧ ∀ᶠ e in 𝓝[>] (0:ℝ),
      ∀ he : e ∈ Ioc (0:ℝ) (1/24),
      (∃! x, x ∈ closedBall a r ∧ f ⟨e,he⟩ x = 0) ∧
      ∀ x ∈ closedBall a r, (fderiv ℝ (f ⟨e,he⟩) x).IsInvertible := by
  obtain ⟨s,hs,hl⟩ := h
  obtain ⟨t,ht,hd⟩ := hd
  obtain ⟨b,hb,hinv⟩ := Metric.mem_nhds_iff.mp hi.eventually_nhds
  obtain ⟨A,hA⟩ := hi
  let M := ‖A.symm.toContinuousLinearMap‖
  obtain ⟨δ,hδ,hd1,hd2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < b ∧ M * δ < 1/2 := by
    have hp : 0 < M + 1 := by unfold M; positivity
    let δ := min (b/2) ((1/2) / (M+1))
    have hδ : 0 < δ := by unfold δ; positivity
    have hm := (le_div_iff₀ hp).mp (show δ ≤ (1/2) / (M+1) from min_le_right _ _)
    exact ⟨δ,hδ,(min_le_left _ _).trans_lt (half_lt_self hb),by nlinarith⟩
  have hn := (hc.continuousAt_fderiv one_ne_zero).preimage_mem_nhds
    (ball_mem_nhds (fderiv ℝ g a) (half_pos hδ))
  obtain ⟨r,hr,hsu⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem hu (inter_mem hs (inter_mem ht hn)))
  refine ⟨r,hr,fun x hx => (hsu hx).1,?_⟩
  have ha : ContinuousAt A.symm (0:F) := A.symm.continuous.continuousAt
  obtain ⟨d,hd0,he⟩ := Metric.mem_nhds_iff.mp
    (ha.preimage_mem_nhds (ball_mem_nhds _ (half_pos hr)))
  filter_upwards [hd, hl (δ/2) (half_pos hδ),hl d hd0] with e hed hed' hed''
  intro he'
  have hbound : ∀ x ∈ closedBall a r, dist (fderiv ℝ (f ⟨e,he'⟩) x) (fderiv ℝ g a) ≤ δ := by
    intro x hx
    obtain ⟨_,hxs,_,hxn⟩ := hsu hx
    have h1 := (hed' he' x hxs).2
    rw [← dist_eq_norm] at h1
    have h2 : dist (fderiv ℝ g x) (fderiv ℝ g a) < δ/2 := hxn
    exact (dist_triangle _ (fderiv ℝ g x) _).trans (by linarith)
  refine ⟨persist_zero A _ a hr (fun x hx => hed he' x (hsu hx).2.2.1) ?_ hd2.le ?_,?_⟩
  · intro x hx
    rw [hA, ← dist_eq_norm]
    exact hbound x hx
  · have hh := (hed'' he' a (mem_of_mem_nhds hs)).1
    rw [hz,sub_zero,← dist_zero_right] at hh
    have hh' : dist (A.symm (f ⟨e,he'⟩ a)) (A.symm 0) < r/2 := he hh
    rw [map_zero,dist_zero_right] at hh'
    exact hh'.le
  · intro x hx
    exact hinv (mem_ball.mpr ((hbound x hx).trans_lt hd1))

end Dust.Spectral

#print axioms Dust.persist_zero
#print axioms Dust.Spectral.RestrictedJetLimit.persist
