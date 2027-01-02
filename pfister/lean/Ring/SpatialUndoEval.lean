import Ring.SpatialUndo
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 1400000

open Filter Topology
variable {s : ℝ}

theorem undo_matrix (A : Matrix (Fin 3) (Fin 3) ℂ) (f g : Fin 3 → ℂ)
    (h : ∀ j, g j = ∑ k, f k * A k j) (j : Fin 3) :
    g j - ∑ k, g k * (1 - A.adjugate) k j = A.det * f j := by
  have he : g = Matrix.vecMul f A := funext h
  change g j - Matrix.vecMul g (1 - A.adjugate) j = _
  rw [Matrix.vecMul_sub,Matrix.vecMul_one,Pi.sub_apply,sub_sub_cancel,he,
    Matrix.vecMul_vecMul,Matrix.mul_adjugate,Matrix.vecMul_smul,Matrix.vecMul_one]
  rfl

theorem undo_eval (hs : 3/2 < s-1) :
    ∀ᶠ u in 𝓝 (0 : Vec), ∀ (x : Coeff) (f : Fin 3 → ℂ) (p : Domain),
      (1 + gradientMatrix hs u p).det ≠ 0 →
      (∀ j, sobolevEmbed hs (diff s j x) p =
        ∑ k, f k * (1 + gradientMatrix hs u p) k j) →
      ∀ j, sobolevEmbed hs (undoRow hs j (u,x)) p = f j := by
  filter_upwards [undoRow_spec hs] with u hu
  intro x f p hd hf j
  apply mul_left_cancel₀ hd
  rw [← source_eval,hu]
  have he := undo_matrix (1 + gradientMatrix hs u p) f
    (fun k => sobolevEmbed hs (diff s k x) p) hf j
  simp only [Fin.sum_univ_three,map_sub,map_add,sub_apply,add_apply,
    strongMul_apply,correction_eval]
  simpa only [Fin.sum_univ_three] using he

end Dust.Spectral.Spatial
