import Ring.MovingPair

noncomputable section
namespace Dust.Spectral

def baseChord (k : Fin 3) : pairAmp := by
  let f : C(movingPair, ℝ) := ⟨fun p => p.2.val k / radial p.2.val,
    ((continuous_apply k).comp continuous_snd.subtypeVal).div
      (radial_cont.comp continuous_snd.subtypeVal)
      (fun p => (radial_pos_ne p.2.property).ne')⟩
  have hb (p : movingPair) : ‖f p‖ ≤ 1 := by
    change ‖p.2.val k / radial p.2.val‖ ≤ 1
    rw [norm_div, Real.norm_of_nonneg (radial_pos_ne p.2.property).le]
    exact div_le_one_of_le₀ ((norm_le_pi_norm p.2.val k).trans (space_norm_le_radial _))
      (radial_pos_ne p.2.property).le
  refine BoundedContinuousFunction.mkOfBound f 2 fun p q => ?_
  rw [dist_eq_norm, show (2 : ℝ) = 1 + 1 by norm_num]
  exact (norm_sub_le _ _).trans (add_le_add (hb p) (hb q))

@[simp] theorem baseChord_apply (k : Fin 3) (p : movingPair) :
    baseChord k p = p.2.val k / radial p.2.val := rfl

theorem baseChord_sq (p : movingPair) : ∑ k, (baseChord k p)^2 = 1 := by
  simp only [baseChord_apply, div_pow, ← Finset.sum_div]
  have he : ∑ k, p.2.val k ^ 2 = radial p.2.val ^ 2 := by
    rw [Fin.sum_univ_three, radial, Real.sq_sqrt (by unfold radiusSq; positivity)]
    rfl
  rw [he, div_self (pow_ne_zero 2 (radial_pos_ne p.2.property).ne')]

def sourcePull : spatialAmp →L[ℝ] pairAmp := by
  let g : C(movingPair, Space) := ⟨fun p => p.1 - p.2.val,
    continuous_fst.sub continuous_snd.subtypeVal⟩
  let L : spatialAmp →ₗ[ℝ] pairAmp :=
    { toFun := fun b => b.compContinuous g
      map_add' := by intros; ext; rfl
      map_smul' := by intros; ext; rfl }
  exact L.mkContinuous 1 fun b => by
    rw [one_mul]
    exact b.norm_compContinuous_le g

@[simp] theorem sourcePull_apply (b : spatialAmp) (p : movingPair) :
    sourcePull b p = b (p.1 - p.2.val) := rfl

end Dust.Spectral
