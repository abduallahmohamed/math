import Ring.RadialDecay

namespace Dust.Spectral

private lemma radius_norm (x : Space) :
    radial x = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 3))‖ := by
  rw [EuclideanSpace.norm_eq]
  simp [radial,radiusSq,Dust.xy,Fin.sum_univ_three,Real.norm_eq_abs]

lemma radial_add_le (x y : Space) : radial (x+y) ≤ radial x + radial y := by
  rw [radius_norm,radius_norm,radius_norm,WithLp.toLp_add]
  exact norm_add_le _ _

lemma radial_neg_eq (x : Space) : radial (-x) = radial x := by
  rw [radius_norm,radius_norm,WithLp.toLp_neg,norm_neg]

lemma radial_abs_sub (x y : Space) : |radial (x-y) - radial x| ≤ radial y := by
  rw [radius_norm,radius_norm,radius_norm,WithLp.toLp_sub]
  exact (abs_norm_sub_norm_le _ _).trans (by simp)

lemma coord_le_radial (x : Space) (i : Fin 3) : |x i| ≤ radial x := by
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm x i).trans (space_norm_le_radial x)

lemma radial_cont : Continuous Dust.radial := by
  unfold radial radiusSq Dust.xy
  fun_prop

end Dust.Spectral
