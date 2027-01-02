import Ring.Schur
noncomputable section
namespace Dust.Spectral
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma compact_kernel (C : E →L[ℝ] E) (L : E →L[ℝ] ℝ) :
    IsCompactOperator C ↔ IsCompactOperator (C.comp (LinearMap.ker L.toLinearMap).subtypeL) := by
  let M := LinearMap.ker L.toLinearMap
  refine ⟨fun hc => hc.comp_clm M.subtypeL,fun hc => ?_⟩
  by_cases hz : ∀ x, L x = 0
  · let J := (ContinuousLinearMap.id ℝ E).codRestrict M hz
    exact hc.comp_clm J
  push Not at hz
  obtain ⟨x,hx⟩ := hz
  let y := (L x)⁻¹ • x
  have hy : L y = 1 := by unfold y; rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hx]
  let P := ContinuousLinearMap.id ℝ E - L.smulRight y
  have hm (v : E) : P v ∈ M := by
    change L (v - L v • y) = 0
    rw [map_sub,map_smul,hy,smul_eq_mul,mul_one,sub_self]
  let J := P.codRestrict M hm
  have hr : IsCompactOperator (_root_.id : ℝ → ℝ) :=
    (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℝ)).mpr inferInstance
  have hk := (hr.comp_clm L).clm_comp (ContinuousLinearMap.toSpanSingleton ℝ (C y))
  convert (hc.comp_clm J).add hk using 1
  funext v
  change C v = C (v - L v • y) + L v • C y
  rw [map_sub,map_smul,sub_add_cancel]

end Dust.Spectral
