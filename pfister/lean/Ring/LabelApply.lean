import Ring.SourceLimit

noncomputable section
open Dust.Finite
namespace Dust.Spectral

variable (K : Type*) [TopologicalSpace K] [CompactSpace K]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 300000

private def labelLinear : C(K, XY →L[ℝ] F) →ₗ[ℝ] C(K, XY) →ₗ[ℝ] C(K, F) :=
  LinearMap.mk₂ ℝ
    (fun A u => ⟨fun k => A k (u k), A.continuous.clm_apply u.continuous⟩)
    (by intros; ext1; rfl)
    (by intros; ext1; rfl)
    (by intros; ext1; simp)
    (by intros; ext1; simp)

private theorem label_bound (A : C(K, XY →L[ℝ] F)) (u : C(K, XY)) :
    ‖labelLinear K A u‖ ≤ 1 * ‖A‖ * ‖u‖ := by
    rw [one_mul, ContinuousMap.norm_le _ (by positivity)]
    intro k
    exact ((A k).le_opNorm (u k)).trans
      (mul_le_mul (A.norm_coe_le_norm k) (u.norm_coe_le_norm k)
        (norm_nonneg (u k)) ((norm_nonneg (A k)).trans (A.norm_coe_le_norm k)))

set_option backward.isDefEq.respectTransparency false in
def labelApply : C(K, XY →L[ℝ] F) →L[ℝ] C(K, XY) →L[ℝ] C(K, F) :=
  LinearMap.mkContinuous₂ (E := C(K, XY →L[ℝ] F)) (F := C(K, XY)) (G := C(K, F)) (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜₃ := ℝ) (labelLinear K (F := F)) 1 (label_bound K (F := F))

@[simp] theorem labelApply_apply (A : C(K, XY →L[ℝ] F)) (u : C(K, XY)) (k : K) :
    labelApply K A u k = A k (u k) := rfl

theorem labelApply_bound (A : C(K, XY →L[ℝ] F)) (u : C(K, XY)) :
    ‖labelApply K A u‖ ≤ ‖A‖ * ‖u‖ := by
  have h := label_bound K A u
  rw [one_mul] at h
  exact h

end Dust.Spectral
#print axioms Dust.Spectral.labelApply_bound
