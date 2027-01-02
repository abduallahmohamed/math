import Ring.SobolevCoords
import Ring.Coordinates

noncomputable section
open MeasureTheory TemperedDistribution Dust.Finite
open scoped SchwartzMap LineDeriv
namespace Dust.Spectral

abbrev Probe := 𝓢(Plane, ℂ)
def probe (l : ℂ →L[ℝ] ℝ) (φ : Probe) (p : XY) := l (φ (xy.symm p))

lemma probe_smooth (l : ℂ →L[ℝ] ℝ) (φ : Probe) : ContDiff ℝ 1 (probe l φ) := by
  have hh : ContDiff ℝ 1 φ := φ.smooth 1
  exact l.contDiff.comp (hh.comp xy.symm.contDiff)

lemma probe_deriv (l : ℂ →L[ℝ] ℝ) (φ : Probe) (p v : Plane) :
    fderiv ℝ (probe l φ) (xy p) (xy v) = l ((∂_{v} φ) p) := by
  have hh : Differentiable ℝ φ := (show ContDiff ℝ 1 φ from φ.smooth 1).differentiable one_ne_zero
  change fderiv ℝ (l ∘ (φ ∘ xy.symm)) (xy p) (xy v) = _
  rw [fderiv_comp _ l.differentiableAt ((hh _).comp _ xy.symm.differentiableAt),
    fderiv_comp _ (hh _) xy.symm.differentiableAt, l.fderiv,xy.symm.fderiv]
  simp [SchwartzMap.lineDerivOp_apply_eq_fderiv]

def IsRealRep (x : Coeff) (f : XY → ℝ) := x =ᵐ[volume] fun p => (f (xy p) : ℂ)

theorem probe_eval {x : Coeff} {f : XY → ℝ} (hx : IsRealRep x f)
    (l : ℂ →L[ℝ] ℝ) (φ : Probe) :
    l (represent 0 x φ) = ∫ q, f q * probe l φ q := by
  have h : represent 0 x = (x : Field) := (represented 0 x _).mpr (by simp)
  rw [h,Lp.toTemperedDistribution_apply]
  have hi := (φ.memLp 2 (by norm_num) volume).integrable_mul (Lp.memLp x)
  refine (l.integral_comp_comm (show Integrable (fun p => φ p • x p) volume from hi)).symm.trans ?_
  rw [← xy_volume.integral_comp xy.toHomeomorph.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards [hx] with p hp
  rw [hp]
  simp only [probe,ContinuousLinearEquiv.symm_apply_apply,smul_eq_mul,mul_comm (φ p),
    ← Complex.real_smul, map_smul]

theorem probe_partial {x : Coeff} {f : XY → ℝ} (hx : IsRealRep x f)
    (l : ℂ →L[ℝ] ℝ) (φ : Probe) (v : Plane) :
    l ((∂_{v} (represent 0 x)) φ) = -(∫ q, f q * fderiv ℝ (probe l φ) q (xy v)) := by
  rw [lineDerivOp_apply_apply,map_neg,map_neg,probe_eval hx]
  congr 1
  apply integral_congr_ae
  filter_upwards with q
  obtain ⟨p,rfl⟩ := xy.surjective q
  simp [probe_deriv, show probe l (∂_{v} φ) (xy p) = l ((∂_{v} φ) p) by simp [probe]]

end Dust.Spectral
