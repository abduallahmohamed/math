import Ring.FieldMirror

noncomputable section
open Dust.RelMotion
namespace Dust.Spectral.Spatial

theorem mirror_inverse (H : Tensor) : (reflectMetric H)⁻¹ = reflectMetric H⁻¹ := by
  let D : Tensor := Matrix.diagonal futureSign
  have hd : D * D = 1 := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [D,← sq,future_sq]
    simp [D,h]
  have hi : D⁻¹ = D := Matrix.inv_eq_left_inv hd
  have he (A : Tensor) : reflectMetric A = D * A * D := by
    ext i j
    simp [D,reflectMetric]
    ring
  rw [he,he,Matrix.mul_inv_rev,Matrix.mul_inv_rev,hi,Matrix.mul_assoc]

theorem mirror_flat : reflectMetric Dust.flat = Dust.flat := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [reflectMetric,← sq,future_sq]
  simp [reflectMetric,Dust.flat,h]

end Dust.Spectral.Spatial
