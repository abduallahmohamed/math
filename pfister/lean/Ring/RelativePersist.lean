import Ring.PersistZero
import Mathlib.Analysis.Calculus.LineDeriv.Basic

noncomputable section
open Filter Topology Metric Set
namespace Dust.Spectral
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

omit [CompleteSpace G] in
private lemma lift_value (J : G →ₗᵢ[ℝ] F) {z : F} (hz : z ∈ range J) :
    J (Function.invFun J z) = z :=
  Function.invFun_eq hz

/-- Difference quotients lie in the target, so their limits also lie there.
The inverse on the target preserves the Fréchet remainder norm. -/
private lemma lift_derivative (J : G →ₗᵢ[ℝ] F) {f : E → F} {x : E}
    (hd : DifferentiableAt ℝ f x) (hr : ∀ᶠ y in 𝓝 x, f y ∈ range J) :
    DifferentiableAt ℝ (Function.invFun J ∘ f) x ∧
    J.toContinuousLinearMap.comp (fderiv ℝ (Function.invFun J ∘ f) x) = fderiv ℝ f x := by
  have hm : ∀ v, fderiv ℝ f x v ∈ LinearMap.range J.toLinearMap := by
    intro v
    apply J.isometry.isClosedEmbedding.isClosed_range.mem_of_tendsto
      (hd.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero
    have ht : Tendsto (fun t : ℝ => x + t • v) (𝓝[≠] 0) (𝓝 x) := by
      have hc : Continuous (fun t : ℝ => x + t • v) := by fun_prop
      simpa only [zero_smul,add_zero] using
        (hc.continuousWithinAt (x := 0) (s := ({0} : Set ℝ)ᶜ)).tendsto
    filter_upwards [ht.eventually hr] with t hy
    exact (LinearMap.range J.toLinearMap).smul_mem t⁻¹
      ((LinearMap.range J.toLinearMap).sub_mem hy hr.self_of_nhds)
  let B := J.equivRange.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((fderiv ℝ f x).codRestrict (LinearMap.range J.toLinearMap) hm)
  have hb : ∀ v, J (B v) = fderiv ℝ f x v := by
    intro v
    exact congrArg Subtype.val (J.equivRange.apply_symm_apply ⟨_,hm v⟩)
  have hf : HasFDerivAt (Function.invFun J ∘ f) B x := by
    apply HasFDerivAt.of_isLittleO
    apply Asymptotics.IsLittleO.of_norm_left
    refine hd.hasFDerivAt.isLittleO.norm_left.congr' ?_ EventuallyEq.rfl
    filter_upwards [hr] with y hy
    simp only [Function.comp_apply]
    rw [← J.norm_map (Function.invFun J (f y) - Function.invFun J (f x) - B (y-x)),
      map_sub J,map_sub J,hb,lift_value J hy,lift_value J hr.self_of_nhds]
  refine ⟨hf.differentiableAt,?_⟩
  rw [hf.fderiv]
  exact ContinuousLinearMap.ext hb

variable [CompleteSpace E]

/-- Frozen inverse continuation in a closed embedded target. The ambient limiting
equation only needs to land in the target to first order at the reference zero. -/
theorem RestrictedJetLimit.persist_relative {f : ThinIndex → E → F} {g : E → F} {a : E}
    (J : G →ₗᵢ[ℝ] F) (A : E ≃L[ℝ] G) (h : RestrictedJetLimit f g a)
    (hd : ∃ t ∈ 𝓝 a, ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ he : e ∈ Ioc (0:ℝ) (1/24),
      ∀ y ∈ t, DifferentiableAt ℝ (f ⟨e,he⟩) y ∧ f ⟨e,he⟩ y ∈ Set.range J)
    (hc : ContDiffAt ℝ 1 g a) (hz : g a = 0)
    (hi : ∀ x, fderiv ℝ g a x = J (A x))
    {u : Set E} (hu : u ∈ 𝓝 a) :
    ∃ r : ℝ, 0 < r ∧ closedBall a r ⊆ u ∧ ∀ᶠ e in 𝓝[>] (0:ℝ),
      ∀ he : e ∈ Ioc (0:ℝ) (1/24),
      (∃! x, x ∈ closedBall a r ∧ f ⟨e,he⟩ x = 0) ∧
      ∀ x ∈ closedBall a r, ∃ B : E ≃L[ℝ] G, ∀ v, fderiv ℝ (f ⟨e,he⟩) x v = J (B v) := by
  obtain ⟨s,hs,hl⟩ := h
  obtain ⟨t,ht,hd⟩ := hd
  have hA : A.toContinuousLinearMap.IsInvertible := ⟨A,rfl⟩
  obtain ⟨b,hb,hinv⟩ := Metric.mem_nhds_iff.mp hA.eventually_nhds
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
    (inter_mem hu (inter_mem hs (inter_mem (interior_mem_nhds.mpr ht) hn)))
  refine ⟨r,hr,fun x hx => (hsu hx).1,?_⟩
  have ha : ContinuousAt A.symm (0:G) := A.symm.continuous.continuousAt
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

  let q := f ⟨e,he'⟩
  let p := Function.invFun J ∘ q
  have hq : ∀ x ∈ closedBall a r, J (p x) = q x :=
    fun x hx => lift_value J (hed he' x (interior_subset (hsu hx).2.2.1)).2
  have hp : ∀ x ∈ closedBall a r, DifferentiableAt ℝ p x ∧
      J.toContinuousLinearMap.comp (fderiv ℝ p x) = fderiv ℝ q x := by
    intro x hx
    have hxt : t ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp (hsu hx).2.2.1
    exact lift_derivative J (hed he' x (mem_of_mem_nhds hxt)).1
      (eventually_of_mem hxt (fun y hy => (hed he' y hy).2))
  have hbnd : ∀ x ∈ closedBall a r, ‖fderiv ℝ p x - A.toContinuousLinearMap‖ ≤ δ := by
    intro x hx
    have hja : J.toContinuousLinearMap.comp A.toContinuousLinearMap = fderiv ℝ g a :=
      ContinuousLinearMap.ext (fun v => (hi v).symm)
    rw [← J.norm_toContinuousLinearMap_comp,ContinuousLinearMap.comp_sub,(hp x hx).2,hja,
      ← dist_eq_norm]
    exact hbound x hx
  constructor
  · have hpa : ‖A.symm (p a)‖ ≤ r/2 := by
      have hh := (hed'' he' a (mem_of_mem_nhds hs)).1
      rw [hz,sub_zero] at hh
      have hv : dist (p a) 0 < d := by
        rw [dist_zero_right, ← J.norm_map, hq a (mem_closedBall_self hr.le)]
        exact hh
      have hh' : dist (A.symm (p a)) (A.symm 0) < r/2 := he hv
      rw [map_zero,dist_zero_right] at hh'
      exact hh'.le
    have hz' : ∀ x ∈ closedBall a r, q x = 0 ↔ p x = 0 := by
      intro x hx
      rw [← hq x hx]
      exact J.toLinearMap.map_eq_zero_iff J.injective
    obtain ⟨x,⟨hx,hpx⟩,hx'⟩ := persist_zero A p a hr (fun y hy => (hp y hy).1) hbnd hd2.le hpa
    exact ⟨x,⟨hx,(hz' x hx).mpr hpx⟩,fun y hy => hx' y ⟨hy.1,(hz' y hy.1).mp hy.2⟩⟩
  · intro x hx
    have hInv : (fderiv ℝ p x).IsInvertible := hinv (mem_ball.mpr (by
      rw [dist_eq_norm]
      exact (hbnd x hx).trans_lt hd1))
    obtain ⟨B,hB⟩ := hInv
    refine ⟨B,fun v => ?_⟩
    have hJB := (hp x hx).2
    rw [← hB] at hJB
    exact congrArg (fun L : E →L[ℝ] F => L v) hJB.symm

end Dust.Spectral
#print axioms Dust.Spectral.RestrictedJetLimit.persist_relative
