import Ring.MovingNewton

open Filter Topology
namespace Dust.Spectral
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Bijectivity identifies each smooth local inverse with the global inverse. -/
theorem moved_inverse (L : SpaceChange E) : ∀ᶠ v in 𝓝 (0:E),
    ContDiff ℝ 1 (Function.invFun (movedPoint L v)) := by
  filter_upwards [moved_regular L] with v hv
  have hs : ContDiff ℝ 1 (movedPoint L v) := contDiff_id.add (L.smooth v)
  apply contDiff_iff_contDiffAt.mpr
  intro y
  obtain ⟨x,rfl⟩ := hv.1.surjective y
  let A := (fderiv ℝ (movedPoint L v) x).toLinearMap
  let e := (A.equivOfDetNeZero (hv.2 x).ne').toContinuousLinearEquiv
  have hd : HasFDerivAt (movedPoint L v) (e : Space →L[ℝ] Space) x :=
    (hs.differentiable one_ne_zero x).hasFDerivAt
  apply (hs.contDiffAt.to_localInverse hd one_ne_zero).congr_of_eventuallyEq
  filter_upwards [(hs.contDiffAt.hasStrictFDerivAt hd one_ne_zero).eventually_right_inverse]
    with z hz
  exact hv.1.injective ((Function.rightInverse_invFun hv.1.surjective z).trans hz.symm)

/-- Transport compactly supported tests through the small spatial deformation. -/
theorem moved_test (L : SpaceChange E) : ∀ᶠ v in 𝓝 (0:E), ∀ φ : Space → ℝ,
    ContDiff ℝ 1 φ → HasCompactSupport φ →
    ∃ ψ : Space → ℝ, ContDiff ℝ 1 ψ ∧ HasCompactSupport ψ ∧ ψ ∘ movedPoint L v = φ := by
  filter_upwards [moved_regular L, moved_inverse L] with v hv hi
  intro φ hφ hk
  have hs : ContDiff ℝ 1 (movedPoint L v) := contDiff_id.add (L.smooth v)
  refine ⟨φ ∘ Function.invFun (movedPoint L v), hφ.comp hi, ?_, ?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact (hk.image hs.continuous)
    intro y hy
    exact ⟨_, subset_closure hy, Function.rightInverse_invFun hv.1.surjective y⟩
  · funext x
    simp only [Function.comp_apply, Function.leftInverse_invFun hv.1.injective x]

end Dust.Spectral
