import Ring.SobolevEmbed
import Ring.BoundedOps

noncomputable section
open MeasureTheory TemperedDistribution
open scoped SchwartzMap Laplacian ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 1000000

def raiseBand (f : 𝓢(Plane, ℂ)) := f - scale⁻¹ • (Δ f)

lemma raiseBand_cancel (f : 𝓢(Plane, ℂ)) :
    B (raiseBand f : Field) = (f : Field) := by
  have hc : scale ≠ 0 := by unfold scale; positivity
  have hl : B (Δ (f : Field)) = scale • (B (f : Field) - (f : Field)) := by
    rw [bessel_laplacian]
    exact (Complex.coe_smul _ _).symm
  change B (SchwartzMap.toTemperedDistributionCLM Plane ℂ volume (f - scale⁻¹ • (Δ f))) = _
  rw [map_sub,map_smul,map_sub,map_smul]
  change B (f : Field) - scale⁻¹ • B ((Δ f : 𝓢(Plane,ℂ)) : Field) = _
  rw [← laplacian_toTemperedDistributionCLM_eq,hl,inv_smul_smul₀ hc,sub_sub_cancel]

theorem raised_inverse (n : ℕ) (f : 𝓢(Plane,ℂ)) :
    smoothPart n (raiseBand^[n] f : Field) = (f : Field) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply,smoothPart,ContinuousLinearMap.comp_apply,ih,raiseBand_cancel]

def bandLift {s : ℝ} {n : ℕ} (hs : s ≤ 2*n) : Coeff →L[ℝ] Coeff :=
  (ContinuousLinearMap.fst ℝ Coeff Coeff).comp ((sAction n hs).op.comp
    (ContinuousLinearMap.inl ℝ Coeff Coeff))

theorem bandLift_spec {s : ℝ} {n : ℕ} (hs : s ≤ 2*n) (f : 𝓢(Plane,ℂ)) :
    represent s (bandLift hs (raiseBand^[n] f : Coeff)) = (f : Field) := by
  let x : Coeff := raiseBand^[n] f
  have h : represent 0 x = (raiseBand^[n] f : Field) := by
    rw [show represent 0 x = (x : Field) from (represented 0 x _).mpr (by simp)]
    exact Lp.toTemperedDistribution_toLp_eq _
  have e := congrArg Prod.fst ((sAction n hs).spec (x,0))
  exact e.trans ((congrArg (smoothPart n) h).trans (raised_inverse n f))

variable {s : ℝ} {n : ℕ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

def bandCoordinate (hs : s ≤ 2*n) (f : 𝓢(Plane,ℂ)) :=
  bandLift hs (raiseBand^[n] f : Coeff)

theorem bandCoordinate_apply (h : 1 < s) (hs : s ≤ 2*n) (f : 𝓢(Plane,ℂ)) (p : Plane) :
    sobolevEmbed h (bandCoordinate hs f) p = f p := by
  have e : represent s (bandCoordinate hs f) = ((f : Coeff) : Field) := by
    rw [Lp.toTemperedDistribution_toLp_eq]
    exact bandLift_spec hs f
  have ha : (sobolevEmbed h (bandCoordinate hs f) : Plane → ℂ) =ᵐ[volume] (f : Plane → ℂ) :=
    (sobolevEmbed_ae h _ _ e).symm.trans (f.coeFn_toLp two_ne_zero volume)
  exact congrFun ((Continuous.ae_eq_iff_eq volume (sobolevEmbed h _).continuous
    f.continuous).mp ha) p

theorem bandCoordinate_smooth (hs : s ≤ 2*n) {f : P → 𝓢(Plane,ℂ)} {t : Set P}
    {m : ℕ∞ω} (hf : ContDiffOn ℝ m (fun x => (raiseBand^[n] (f x) : Coeff)) t) :
    ContDiffOn ℝ m (fun x => bandCoordinate hs (f x)) t :=
  (bandLift hs).contDiff.comp_contDiffOn hf

theorem bandCoordinate_deriv (hs : s ≤ 2*n) {f : P → 𝓢(Plane,ℂ)}
    {L : P →L[ℝ] Coeff} {x : P}
    (hf : HasFDerivAt (fun y => (raiseBand^[n] (f y) : Coeff)) L x) :
    HasFDerivAt (fun y => bandCoordinate hs (f y)) ((bandLift hs).comp L) x :=
  (bandLift hs).hasFDerivAt.comp x hf

end Dust.Spectral
