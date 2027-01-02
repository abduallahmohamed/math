import Ring.WaveDisk

noncomputable section
open Real
namespace Dust.Spectral
variable {a : ℝ}
set_option maxHeartbeats 800000

lemma spin_bound (h : 1 < a) (k : ℤ) (V : DiskVector h) (θ : ℝ) :
    ‖spinVector h k V θ‖ ≤ 2*‖V‖ := by
  let c := circleMap 0 1 θ ^ (-k)
  have hc : ‖c‖ = 1 := by simp [c,norm_zpow]
  have hr : ‖c.re‖ ≤ 1 := (Complex.abs_re_le_norm _).trans_eq hc
  have hi : ‖c.im‖ ≤ 1 := (Complex.abs_im_le_norm _).trans_eq hc
  have aux (v : DiskH h) (hv : ‖v‖ ≤ ‖V‖) (r : ℝ) (ht : ‖r‖ ≤ 1) :
      ‖r • diskTurn h θ v‖ ≤ ‖V‖ := by
    rw [norm_smul,diskTurn_norm]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans hv
  have ha := aux V.1 (by rw [Prod.norm_def]; exact le_max_left _ _)
  have hb := aux V.2 (by rw [Prod.norm_def]; exact le_max_right _ _)
  rw [two_mul,Prod.norm_def]
  exact max_le ((norm_sub_le _ _).trans (add_le_add (ha _ hr) (hb _ hi)))
    ((norm_add_le _ _).trans (add_le_add (hb _ hr) (ha _ hi)))

lemma wave_bound (h : 1 < a) (k : ℤ) (V : DiskVector h) :
    ‖waveDisk h k V‖ ≤ 2*‖V‖ := by
  rw [waveDisk,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos (by positivity : 0 < 2*π)]
  apply (inv_mul_le_iff₀ (by positivity : 0 < 2*π)).mpr
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := 2*π) (fun θ _ => spin_bound h k V θ)
  rwa [sub_zero,abs_of_pos (by positivity : 0 < 2*π),mul_comm (2*‖V‖)] at hb

def waveMap (h : 1 < a) (k : ℤ) : DiskVector h →L[ℝ] DiskVector h :=
  let P : DiskVector h →ₗ[ℝ] DiskVector h := {
    toFun := waveDisk h k
    map_add' := by
      intro X Y
      have he : spinVector h k (X+Y) = fun t => spinVector h k X t + spinVector h k Y t := by
        funext t
        apply Prod.ext <;> simp [spinVector,smul_add] <;> abel
      rw [waveDisk,he,intervalIntegral.integral_add ((spin_cont h k X).intervalIntegrable _ _)
        ((spin_cont h k Y).intervalIntegrable _ _),smul_add]
      rfl
    map_smul' := by
      intro r X
      have he : spinVector h k (r • X) = fun t => r • spinVector h k X t := by
        funext t
        apply Prod.ext <;> simp [spinVector,smul_add,smul_sub,smul_comm r]
      rw [waveDisk,he,intervalIntegral.integral_smul,smul_comm]
      rfl }
  P.mkContinuous 2 (wave_bound h k)

lemma waveMap_apply (h : 1 < a) (k : ℤ) (V : DiskVector h) :
    waveMap h k V = waveDisk h k V := rfl

end Dust.Spectral
