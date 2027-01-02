import Mathlib.Analysis.Normed.Operator.Extend

noncomputable section
namespace Dust.Spectral.Spatial

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [AddCommGroup G] [Module ℝ G] [TopologicalSpace G] [T2Space G]

/-- An injective realization makes the bounded lift on the dense subspace
linear. Its extension realizes the same values everywhere. -/
theorem bounded_lift_dense (A : E →L[ℝ] G) (B : F →L[ℝ] G) (hi : Function.Injective B)
    (D : Submodule ℝ E) (hd : Dense (D : Set E)) (C : ℝ) (hc : 0 ≤ C)
    (h : ∀ a ∈ D, ∃ b, B b = A a ∧ ‖b‖ ≤ C * ‖a‖) :
    ∃ T : E →L[ℝ] F, ∀ a, B (T a) = A a := by
  choose f hf using fun a : D => h a a.property
  have he (a : D) : B (f a) = A a := (hf a).1
  let L : D →ₗ[ℝ] F :=
    { toFun := f
      map_add' := by
        intro a b
        apply hi
        rw [he,map_add,he,he,Submodule.coe_add,map_add]
      map_smul' := by
        intro c a
        apply hi
        rw [he,RingHom.id_apply,map_smul,he,Submodule.coe_smul_of_tower,map_smul] }
  let S := L.mkContinuous |C| (fun a => by rw [abs_of_nonneg hc]; exact (hf a).2)
  have dense : DenseRange D.subtypeL := by
    change Dense (Set.range (Subtype.val : D → E))
    rwa [Subtype.range_coe]
  refine ⟨S.extend D.subtypeL, ?_⟩
  apply isClosed_property dense (isClosed_eq (B.continuous.comp (S.extend D.subtypeL).continuous)
    A.continuous)
  intro a
  rw [Function.comp_apply,ContinuousLinearMap.extend_eq _ dense isUniformEmbedding_subtypeVal.isUniformInducing]
  exact he a

end Dust.Spectral.Spatial
