import Ring.WeakSource

/-! The radial Jacobian absorbs the inverse-distance singularity, giving
a bound uniform in the source for bounded test fields. -/
noncomputable section
open MeasureTheory Set Real Filter Topology
namespace Dust.Finite

theorem pairing_L1 {L C k M : ℝ} {F G u v : Scalar} (hL : 0<L) (hc : 0≤C) (hm : 0≤M)
    (h : Source L C k F G) (hu : Continuous (Function.uncurry u))
    (hv : Continuous (Function.uncurry v)) (bu : ∀ x z, ‖u x z‖ ≤ M)
    (bv : ∀ x z, ‖v x z‖ ≤ M) :
    (∫ p in puncture L, ‖Function.uncurry (pairing F G u v) p‖) ≤ L*(2*π)*(C*M + C*M) := by
  let D : Scalar := fun x z => ‖pairing F G u v x z‖
  have cont : ContinuousOn (Function.uncurry D) (puncture L) := by
    obtain ⟨_,_,_,_,hF,hG,_⟩ := h.regular
    exact ((hF.cont.mul hu.continuousOn).add (hG.cont.mul hv.continuousOn)).norm
  have bound (r : ℝ) (hr : r ∈ Ioc 0 L) (t : ℝ) : ‖bulk D r t‖ ≤ C*M + C*M := by
    have e : ‖bulk D r t‖ = ‖(r*polarVal F r t)*polarVal u r t +
        (r*polarVal G r t)*polarVal v r t‖ := by
      rw [show (r*polarVal F r t)*polarVal u r t + (r*polarVal G r t)*polarVal v r t =
        r * polarVal (pairing F G u v) r t by unfold polarVal pairing; ring]
      simp only [D, bulk, polarVal, norm_mul, norm_norm]
    rw [e]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul (r*polarVal G r t)]
    exact add_le_add (mul_le_mul (h.bounded r hr t).1 (bu _ _) (norm_nonneg _) hc)
      (mul_le_mul (h.bounded r hr t).2 (bv _ _) (norm_nonneg _) hc)
  change (∫ p in puncture L, Function.uncurry D p) ≤ _
  rw [cartesian_integral hL (by positivity) cont bound]
  have angular (r : ℝ) (hr : r ∈ Ioc 0 L) :
      ‖∫ t in Ioc 0 (2*π), bulk D r t‖ ≤ 2*π*(C*M + C*M) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have hi : IntegrableOn (fun _ : ℝ => C*M + C*M) (Ioc 0 (2*π)) :=
      integrableOn_const measure_Ioc_lt_top.ne
    refine (integral_mono_of_nonneg (ae_of_all _ (fun _ => norm_nonneg _)) hi
      (ae_of_all _ (bound r hr))).trans ?_
    rw [setIntegral_const, volume_real_Ioc, sub_zero, max_eq_left (by positivity), smul_eq_mul]
  have hi : IntegrableOn (fun _ : ℝ => 2*π*(C*M+C*M)) (Ioc 0 L) :=
    integrableOn_const measure_Ioc_lt_top.ne
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_of_nonneg (ae_of_all _ (fun _ => norm_nonneg _)) hi ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr using angular r hr
  rw [setIntegral_const, volume_real_Ioc, sub_zero, max_eq_left hL.le, smul_eq_mul, mul_assoc L]
end Dust.Finite
#print axioms Dust.Finite.pairing_L1
