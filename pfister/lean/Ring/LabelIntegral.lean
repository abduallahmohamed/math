import Ring.SourceLimit

open MeasureTheory
noncomputable section
namespace Dust.Spectral
variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- Weight a continuous family of coefficients label by label. -/
def labelWeight : C(K,ℝ) →L[ℝ] C(K,Coeff) →L[ℝ] C(K,Coeff) := by
  let B : C(K,ℝ) →ₗ[ℝ] C(K,Coeff) →ₗ[ℝ] C(K,Coeff) :=
    { toFun := fun w =>
        { toFun := fun f => ⟨fun x => w x • f x, w.continuous.smul f.continuous⟩
          map_add' := by intros; ext x; simp [smul_add]
          map_smul' := by intro c f; apply ContinuousMap.ext; intro x; exact smul_comm (w x) c (f x) }
      map_add' := by intros; ext f x; simp [add_smul]
      map_smul' := by intros; ext f x; simp [mul_smul] }
  refine B.mkContinuous₂ 1 ?_
  intro w f
  rw [one_mul, ContinuousMap.norm_le _ (by positivity)]
  intro x
  change ‖w x • f x‖ ≤ ‖w‖ * ‖f‖
  rw [norm_smul]
  exact mul_le_mul (w.norm_coe_le_norm x) (f.norm_coe_le_norm x) (norm_nonneg _) (norm_nonneg _)

@[simp] theorem labelWeight_apply (w : C(K,ℝ)) (f : C(K,Coeff)) (x : K) :
    labelWeight w f x = w x • f x := rfl

variable [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsFiniteMeasure μ]

theorem label_integrable (f : C(K,Coeff)) : Integrable f μ := by
  exact f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Integrate coefficient families over a compact space of labels. -/
def labelIntegral : C(K,Coeff) →L[ℝ] Coeff := by
  let A : C(K,Coeff) →ₗ[ℝ] Coeff :=
    { toFun := fun f => ∫ x, f x ∂μ
      map_add' := fun f g => integral_add (label_integrable μ f) (label_integrable μ g)
      map_smul' := fun c f => integral_smul c f }
  refine A.mkContinuous (μ.real Set.univ) ?_
  intro f
  rw [mul_comm]
  exact norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall f.norm_coe_le_norm)

@[simp] theorem labelIntegral_apply (f : C(K,Coeff)) :
    labelIntegral μ f = ∫ x, f x ∂μ := rfl

end Dust.Spectral
#print axioms Dust.Spectral.labelIntegral_apply
#print axioms Dust.Spectral.labelWeight_apply
