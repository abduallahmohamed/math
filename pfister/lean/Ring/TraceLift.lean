import Ring.TraceExtension
import Ring.TraceDense
import Ring.TraceEnergy
import Ring.TraceWindow
import Ring.TraceChain

noncomputable section
open scoped BoundedContinuousFunction ContDiff
namespace Dust.Spectral.Spatial
variable {s : ℝ}

def traceCore (hs : 3/2 < s) : Submodule ℝ Coeff where
  carrier := {a | ContDiff ℝ ∞ (scalar hs a)}
  zero_mem' := by
    change ContDiff ℝ ∞ (scalar hs 0)
    rw [show scalar hs 0 = fun _ => 0 by funext p; simp [scalar]]
    exact contDiff_const
  add_mem' := by
    intro a b ha hb
    have he : scalar hs (a+b) = scalar hs a + scalar hs b := by
      funext p
      simp [scalar]
    change ContDiff ℝ ∞ (scalar hs (a+b))
    rw [he]
    exact ContDiff.add ha hb
  smul_mem' := by
    intro c a ha
    have he : scalar hs (c • a) = fun p => c * scalar hs a p := by
      funext p
      simp [scalar,Complex.real_smul]
    change ContDiff ℝ ∞ (scalar hs (c • a))
    rw [he]
    exact contDiff_const.mul ha

theorem traceCore_dense (hs : 3/2 < s) : Dense (traceCore hs : Set Coeff) := by
  apply Dense.mono _ (trace_dense hs)
  rintro a ⟨f,hf,he⟩
  change ContDiff ℝ ∞ (scalar hs a)
  have h : scalar hs a = Complex.reCLM ∘ f := by
    funext p
    rw [scalar,he]
    rfl
  rw [h]
  exact Complex.reCLM.contDiff.comp hf

private theorem meridian_radius (p : Space) : radial (meridianPoint p) = radial p := by
  change Real.sqrt ((cylR p)^2 + 0^2 + (p 2)^2) =
    Real.sqrt ((p 0)^2 + (p 1)^2 + (p 2)^2)
  rw [cylR,Real.sq_sqrt (by positivity),zero_pow (by decide : (2:ℕ) ≠ 0),add_zero]

private theorem trace_target (hs : 3/2 < s) (χ : TraceCut) :
    ∃ A : Coeff →L[ℝ] (Domain →ᵇ ℂ), ∀ a (p : Domain),
      A a p = ((χ.val p.ofLp * scalar hs a (meridianPoint p.ofLp) : ℝ) : ℂ) := by
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  obtain ⟨c,hc⟩ := smooth_coord hs (Complex.ofRealCLM.contDiff.comp
    (χ.smooth.comp L.contDiff)) ((χ.compact.comp_homeomorph L.toHomeomorph).comp_left rfl)
  have hm : Continuous meridianPoint := by
    rw [continuous_pi_iff]
    intro i
    fin_cases i <;> simp [meridianPoint,cylR] <;> fun_prop
  let M : C(Domain,Domain) := ⟨L.symm ∘ meridianPoint ∘ L,
    L.symm.continuous.comp (hm.comp L.continuous)⟩
  let P := BoundedContinuousFunction.compContinuousCLM ℂ ℝ M
  let B := ContinuousLinearMap.mul ℝ (Domain →ᵇ ℂ) (sobolevEmbed hs c)
  refine ⟨B.comp (P.comp ((sobolevEmbed hs).comp realCoeff)),fun a p => ?_⟩
  change sobolevEmbed hs c p * sobolevEmbed hs (realCoeff a) (M p) = _
  rw [hc,realCoeff_apply,Complex.ofReal_mul]
  rfl

theorem trace_lift (ht : 3/2 < s-1) (hb : ∀ χ, TraceBound s (s-1) χ) : CylinderTrace ht := by
  let hs : 3/2 < s := by linarith
  obtain ⟨χ,hχ⟩ := trace_window
  obtain ⟨A,hA⟩ := trace_target hs χ
  obtain ⟨C,hc,hb'⟩ := hb χ
  obtain ⟨β,hβ,_⟩ := ball_cut (by norm_num : (0:ℝ) < 4)
  obtain ⟨B,hB⟩ := cut_mul_exists hs β.smooth β.compact
  let K := B.comp realCoeff
  have hl (a : Coeff) (ha : a ∈ traceCore hs) :
      ∃ b, sobolevEmbed ht b = A a ∧ ‖b‖ ≤ C * ‖K‖ * ‖a‖ := by
    let f := β.val * scalar hs a
    have hf : ContDiff ℝ ∞ f := β.smooth.mul ha
    have rep : LocalRep s (K a) f := by
      apply rep_embed hs
      intro p
      rw [ContinuousLinearMap.comp_apply,hB,realCoeff_apply,← Complex.ofReal_mul]
      rfl
    obtain ⟨b,hrep,hn⟩ := hb' _ _ rep hf β.compact.mul_right
    refine ⟨b,?_,hn.trans ?_⟩
    · apply BoundedContinuousFunction.ext
      intro p
      rw [rep_value hrep ht (trace_smooth χ hf).1.continuous,hA]
      simp only [Pi.mul_apply,Function.comp_apply,f]
      by_cases hp : radial p.ofLp ≤ 4
      · rw [hβ _ ((meridian_radius p.ofLp).trans_le hp),one_mul]
      have hz : χ.val p.ofLp = 0 := χ.zero (fun h => hp h.2.le)
      rw [hz,zero_mul,zero_mul]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (K.le_opNorm _) hc
  obtain ⟨T,hT⟩ := bounded_lift_dense A (sobolevEmbed ht) (sobolevEmbed_injective ht)
    (traceCore hs) (traceCore_dense hs) (C * ‖K‖) (by positivity) hl
  refine ⟨T,fun a p => ?_⟩
  rw [hT,hA]
  refine ⟨Complex.ofReal_im _,fun hp => ?_,fun hl hu => ?_⟩
  · rw [χ.zero (x := p.ofLp) (fun h => hp.not_gt h.2),zero_mul,Complex.ofReal_zero]
  rw [hχ _ hl hu,one_mul]

end Dust.Spectral.Spatial
