import Ring.SpaceChange

noncomputable section
open scoped ContDiff BoundedContinuousFunction
namespace Dust.Spectral
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem move_entry (L : SpaceChange E) (i j : Fin 3) :
    ∃ T : E →L[ℝ] spatialAmp, ∀ v x, T v x = fderiv ℝ (L.u v) x (Pi.single j 1) i := by
  let b : Space := Pi.single j 1
  let f (v : E) : C(Space,ℝ) := ⟨fun x => fderiv ℝ (L.u v) x b i, by
    have h := (L.smooth v).continuous_fderiv one_ne_zero
    exact (continuous_apply i).comp (h.clm_apply continuous_const)⟩
  have hbound (v : E) (x : Space) : ‖f v x‖ ≤ L.cost * ‖v‖ := by
    refine (norm_le_pi_norm (fderiv ℝ (L.u v) x b) i).trans
      (((fderiv ℝ (L.u v) x).le_opNorm b).trans ?_)
    simpa [b,Pi.norm_single] using L.bound v x
  let g (v : E) := BoundedContinuousFunction.mkOfBound (f v)
    (L.cost * ‖v‖ + L.cost * ‖v‖) (fun x y => by
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (add_le_add (hbound v x) (hbound v y)))
  have hd (v : E) := (L.smooth v).differentiable one_ne_zero
  let T : E →ₗ[ℝ] spatialAmp :=
    { toFun := g
      map_add' := by
        intro v w
        ext x
        change fderiv ℝ (L.u (v+w)) x b i = fderiv ℝ (L.u v) x b i + fderiv ℝ (L.u w) x b i
        rw [map_add,fderiv_add (hd v x) (hd w x)]
        rfl
      map_smul' := by
        intro c v
        ext x
        change fderiv ℝ (L.u (c • v)) x b i = c • fderiv ℝ (L.u v) x b i
        rw [map_smul,fderiv_const_smul (hd v x)]
        rfl }
  exact ⟨T.mkContinuous L.cost (fun v =>
    (BoundedContinuousFunction.norm_le (mul_nonneg L.nonneg (norm_nonneg v))).mpr (hbound v)),
    fun _ _ => rfl⟩

private def moveMatrix (L : SpaceChange E) (v : E) : Matrix (Fin 3) (Fin 3) spatialAmp :=
  fun i j => BoundedContinuousFunction.const Space ((Pi.single j 1 : Space) i) +
    (move_entry L i j).choose v

/-- The signed Jacobian of the spatial change as a bounded continuous field. -/
def moveDet (L : SpaceChange E) (v : E) : spatialAmp := (moveMatrix L v).det

theorem moveDet_apply (L : SpaceChange E) (v : E) (x : Space) :
    moveDet L v x = (fderiv ℝ (movedPoint L v) x).det := by
  change ((moveMatrix L v).det) x = LinearMap.det (fderiv ℝ (movedPoint L v) x).toLinearMap
  rw [← LinearMap.det_toMatrix',Matrix.det_fin_three,Matrix.det_fin_three]
  have he (i j : Fin 3) : moveMatrix L v i j x =
      LinearMap.toMatrix' (fderiv ℝ (movedPoint L v) x).toLinearMap i j := by
    rw [LinearMap.toMatrix'_apply,moved_jac]
    exact congrArg ((Pi.single j 1 : Space) i + ·) ((move_entry L i j).choose_spec v x)
  simp only [mul_apply,add_apply,sub_apply,he]

theorem moveDet_smooth (L : SpaceChange E) : ContDiff ℝ ∞ (moveDet L) := by
  unfold moveDet
  simp only [Matrix.det_fin_three, moveMatrix]
  fun_prop

end Dust.Spectral
