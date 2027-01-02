import Ring.TrialTube
noncomputable section
open Dust.Finite Dust.Clock Real
open scoped ContDiff
namespace Dust.Spectral

theorem lap_derivative {ε δ : ℝ} (he : 0 < ε) {W : XY → XY} (hw : BaselineChart W)
    {T : Tube} (hx : T.X = scaledSection ε (deform W)) (hr : T.rate = lapRate δ ε)
    (a : Disk) :
    fderiv ℝ T.X a (T.turn a) =
      ![δ * (sectionVelocity W (a 0,a 1)).1, δ * (sectionVelocity W (a 0,a 1)).2] := by
  let P : Disk →L[ℝ] XY := (ContinuousLinearMap.proj 0).prod (ContinuousLinearMap.proj 1)
  have hP (b : Disk) : P b = (b 0,b 1) := rfl
  have hi : Function.Injective P := by
    intro u v h
    rw [hP,hP,Prod.mk.injEq] at h
    ext i
    fin_cases i
    · exact h.1
    · exact h.2
  have hf : ContDiff ℝ ∞ (deform W) := contDiff_id.add hw.smooth
  have hd := (((hf.differentiable (by simp) (P a)).hasFDerivAt.comp a P.hasFDerivAt).const_smul ε).const_add ((1,0) : XY)
  have hg : (fun b => (1,0) + (ε • (deform W ∘ P)) b) = P ∘ T.X := by
    ext b <;> simp [hx,hP,scaledSection]
  rw [hg] at hd
  have hd' := hd.unique (P.hasFDerivAt.comp a ((T.smooth.differentiable (by simp)) a).hasFDerivAt)
  apply hi
  change (P.comp (fderiv ℝ T.X a)) (T.turn a) = _
  rw [← hd']
  simp only [Tube.turn, hr, lap_rate, smul_apply,
    ContinuousLinearMap.comp_apply, map_smul, smul_smul, div_mul_cancel₀ _ he.ne']
  ext <;> simp [hP,sectionVelocity,mul_assoc]
end Dust.Spectral
