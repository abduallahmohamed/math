import Ring.WeightedSpin
import Ring.SpinPair
import Ring.SpinIntegrable
import Ring.AngularMean

open Dust.Finite MeasureTheory Set
noncomputable section
namespace Dust.Spin
set_option maxHeartbeats 1600000

theorem equilibrium_spin {u : XY → XY} {k : NNReal} {s : Set XY} {ε t : ℝ}
    {w P : XY → ℝ} (h : LocalChart u k s) (hs : MeasurableSet s)
    (he : 0 < ε) (he' : ε ≤ 1/24) (hw : Continuous w) (hn : ∀ x, 0 ≤ w x)
    (hm : 0 < (volume.restrict s) (Function.support w))
    (hsub : Function.support w ⊆ s)
    (hwp : ContDiff ℝ 1 (w * P)) (ht : ∀ x, turnD (w * P) x = 0)
    (hX : ContDiff ℝ 2 (fun x => (deform u x).1))
    (eq : ∀ᵐ x ∂volume.restrict s,
      P x * turnD (turnD (fun z => (deform u z).1)) x +
        signedField u s w (radialPart ε 1 0) (deform u x) =
      t * ((1+ε*(deform u x).1)^3)⁻¹) : 0 < t := by
  let μ := volume.restrict s
  let X := fun x => (deform u x).1
  let f := radialForce ε X (fun x => (deform u x).2)
  let g := fun p : XY × XY => w p.1 * (w p.2 * f p)
  let acc := fun x => (w * P) x * turnD (turnD X) x
  have hsub' : s ⊆ closedRegion 3 := by
    intro p hp
    show p.1^2+p.2^2 ≤ 3^2
    linarith [h.inside p hp]
  have hwc := HasCompactSupport.of_support_subset_isCompact (compact_closedRegion 3)
    (hsub.trans hsub')
  have hpc : HasCompactSupport (w * P) := hwc.mul_right
  have hd : ContDiff ℝ 1 (turnD X) := (hX.fderiv_right (m := 1) (by norm_num)).clm_apply
    (contDiff_snd.neg.prodMk contDiff_fst)
  have ha : Integrable acc μ := (angular_integrable hwp.continuous hpc hd).integrableOn
  have hz : ∫ x, acc x ∂μ = 0 := by
    change ∫ x in s, acc x = 0
    rw [← integral_indicator hs, indicator_eq_self.mpr]
    · exact angular_acceleration_mean hwp hpc ht hX
    intro x hx
    apply hsub
    contrapose hx
    simp [acc, Function.notMem_support.mp hx]
  have hi : Integrable g (μ.prod μ) := radial_integrable h hs he he' hw
  have hp : 0 < ∫ p, g p ∂μ.prod μ :=
    weighted_mean hn hm (radial_pair_pos h hs he he') hi
  rw [integral_prod _ hi] at hp
  have pos : 0 < ∫ x, acc x + (∫ y, g (x,y) ∂μ) ∂μ := by
    rw [integral_add ha hi.integral_prod_left,hz,zero_add]
    exact hp
  obtain ⟨W,hW⟩ := (compact_closedRegion 3).exists_bound_of_continuousOn hw.continuousOn
  by_contra! ht'
  apply pos.not_ge
  apply integral_nonpos_of_ae
  filter_upwards [ae_restrict_mem hs,eq] with x hx heq
  have heq' : signedField u s w (radialPart ε 1 0) (deform u x) =
      ∫ y, w y * f (x,y) ∂μ :=
    (Dust.Spectral.sample_integral h hs hw.measurable (le_max_right W 0)
      (fun y hy => (hW y (hsub' hy)).trans (le_max_left _ _))
      (h.ring_sample he he' (by norm_num : (1:ℝ)^2+0^2 ≤ 1)) x (hsub' hx)).2
  rw [heq'] at heq
  change w x * P x * turnD (turnD X) x + (∫ y, w x * (w y * f (x,y)) ∂μ) ≤ 0
  rw [integral_const_mul,mul_assoc,← mul_add]
  apply mul_nonpos_of_nonneg_of_nonpos (hn x)
  exact heq.trans_le (mul_nonpos_of_nonpos_of_nonneg ht'
    (inv_nonneg.mpr (pow_nonneg (radial_pos h he he' x hx).le _)))
end Dust.Spin
