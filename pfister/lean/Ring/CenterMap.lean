import Ring.FullKernel

noncomputable section
open Dust.Finite Dust.Clock Set MeasureTheory
namespace Dust.Spectral
variable {a : ℝ}
set_option maxHeartbeats 700000

lemma center_integrand (h : 1 < a) (V : DiskVector h) :
    Integrable (fun x => density x * (vectorValue h V x).1) := by
  have hc : Continuous (fun x => (vectorValue h V x).1) :=
    Complex.continuous_re.comp
      ((sobolevEmbed h (extendH h V.1)).continuous.comp Finite.xy.symm.continuous)
  have hs := HasCompactSupport.of_support_subset_isCompact (compact_closedRegion (3/2))
    density_support
  exact (Clock.density_smooth.continuous.mul hc).integrable_of_hasCompactSupport hs.mul_right

def centerLinear (h : 1 < a) : DiskVector h →ₗ[ℝ] ℝ where
  toFun := centerShift h
  map_add' V W := by
    unfold centerShift
    rw [← integral_add (center_integrand h V).integrableOn (center_integrand h W).integrableOn]
    simp [vectorValue,diskValue,mul_add]
  map_smul' c V := by
    simp only [centerShift,RingHom.id_apply,smul_eq_mul,← integral_const_mul]
    simp only [vectorValue,diskValue,Prod.smul_fst,map_smul,smul_eq_mul]
    simp_rw [mul_left_comm _ c]

lemma center_bound (h : 1 < a) (V : DiskVector h) :
    ‖centerShift h V‖ ≤
      ((∫ x in {x : XY | x.1^2+x.2^2 < 4}, ‖density x‖) * ‖sobolevEmbed h‖) * ‖V‖ := by
  have hi : Integrable density :=
    Clock.density_smooth.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (compact_closedRegion (3/2)) density_support)
  rw [mul_assoc,← integral_mul_const]
  apply norm_integral_le_of_norm_le (hi.norm.integrableOn.mul_const _)
  filter_upwards with x
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hv : ‖extendH h V.1‖ ≤ ‖V‖ := by
    rw [extendH_norm,Prod.norm_def]
    exact le_max_left _ _
  exact (Complex.abs_re_le_norm _).trans
    (((sobolevEmbed h (extendH h V.1)).norm_coe_le_norm (Finite.xy.symm x)).trans
      (((sobolevEmbed h).le_opNorm _).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _))))

def centerMap (h : 1 < a) : DiskVector h →L[ℝ] ℝ :=
  (centerLinear h).mkContinuous _ (center_bound h)

theorem centerMap_apply (h : 1 < a) (V : DiskVector h) : centerMap h V = centerShift h V := rfl

end Dust.Spectral
