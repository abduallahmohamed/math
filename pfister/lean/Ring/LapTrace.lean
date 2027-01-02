import Ring.TrialTube
import Mathlib.LinearAlgebra.Trace
noncomputable section
open Dust.Finite Dust.Clock Real
open scoped ContDiff
namespace Dust.Spectral

def labelCurrent (δ ε : ℝ) (b : XY → ℝ) (p : Space) : Space :=
  let a : XY := (p 0,p 1)
  (-(δ^2/2) * density a) • (![δ * Real.sqrt (speedSq a) / ε * (-a.2),
    δ * Real.sqrt (speedSq a) / ε * a.1,δ * b a] : Space)

private lemma lap_aux {g k : XY → ℝ} {p : Space}
    (hg : DifferentiableAt ℝ g (p 0,p 1)) (hk : DifferentiableAt ℝ k (p 0,p 1))
    (ht : fderiv ℝ g (p 0,p 1) (-p 1,p 0) = 0) :
    let J := fun q : Space => (![g (q 0,q 1) * (-q 1),g (q 0,q 1) * q 0,k (q 0,q 1)] : Space)
    DifferentiableAt ℝ J p ∧ LinearMap.trace ℝ Space (fderiv ℝ J p).toLinearMap = 0 := by
  intro J
  let P : Space →L[ℝ] XY := (ContinuousLinearMap.proj 0).prod (ContinuousLinearMap.proj 1)
  have hP (q : Space) : P q = (q 0,q 1) := rfl
  have h := hg.hasFDerivAt.comp p P.hasFDerivAt
  have h₀ := h.mul ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 3 => ℝ) 1).hasFDerivAt (x:=p)).neg
  have h₁ := h.mul ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 3 => ℝ) 0).hasFDerivAt (x:=p))
  have h₂ := hk.hasFDerivAt.comp p P.hasFDerivAt
  have hd : DifferentiableAt ℝ J p := by
    apply differentiableAt_pi.mpr
    intro i
    fin_cases i
    · exact h₀.differentiableAt
    · exact h₁.differentiableAt
    · exact h₂.differentiableAt
  refine ⟨hd,?_⟩
  have he (i : Fin 3) (v : Space) : fderiv ℝ J p v i = fderiv ℝ (fun q => J q i) p v := by
    exact DFunLike.congr_fun ((ContinuousLinearMap.proj i).hasFDerivAt.comp p hd.hasFDerivAt).fderiv.symm v
  rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin 3))]
  simp only [Matrix.trace, Fin.sum_univ_three, Matrix.diag_apply,LinearMap.toMatrix_apply,
    Pi.basisFun_repr,Pi.basisFun_apply,ContinuousLinearMap.coe_coe,he]
  change fderiv ℝ (g ∘ P * -⇑(ContinuousLinearMap.proj 1 : Space →L[ℝ] ℝ)) p _ +
    fderiv ℝ (g ∘ P * ⇑(ContinuousLinearMap.proj 0 : Space →L[ℝ] ℝ)) p _ +
    fderiv ℝ (k ∘ P) p _ = _
  rw [h₀.fderiv,h₁.fderiv,h₂.fderiv]
  rw [show (-p 1,p 0) = (-p 1) • ((1,0) : XY) + p 0 • ((0,1) : XY) by simp,
    map_add,map_smul,map_smul] at ht
  simpa [hP,Pi.single_apply,show ((0,0):XY) = 0 from rfl] using ht

theorem labelCurrent_trace (δ ε : ℝ) {b : XY → ℝ} {p : Space}
    (hb : DifferentiableAt ℝ b (p 0,p 1)) :
    DifferentiableAt ℝ (labelCurrent δ ε b) p ∧
    LinearMap.trace ℝ Space (fderiv ℝ (labelCurrent δ ε b) p).toLinearMap = 0 := by
  let g := fun a : XY => (-(δ^2/2) * density a) * (δ * √(speedSq a) / ε)
  let k := fun a : XY => (-(δ^2/2) * density a) * (δ * b a)
  have hd : ContDiff ℝ 1 (fun a => (-(δ^2/2) * density a)) :=
    contDiff_const.mul (Dust.Clock.density_smooth.of_le (by simp))
  have hs : ContDiff ℝ 1 (fun a => √(speedSq a)) :=
    (speed_smooth.of_le (by simp)).sqrt (fun a => (clock_positive a).ne')
  have hg : ContDiff ℝ 1 g := hd.mul ((contDiff_const.mul hs).div_const ε)
  have hk : DifferentiableAt ℝ k (p 0,p 1) :=
    (hd.differentiable one_ne_zero _).mul ((differentiableAt_const δ).mul hb)
  have ht : fderiv ℝ g (p 0,p 1) (-p 1,p 0) = 0 :=
    radial_turn (v:=fun r => (-(δ^2/2) * normalizedWeight r) *
      (δ * √(Dust.Clock.p normalizedWeight r) / ε)) hg _
  have he : labelCurrent δ ε b =
      fun q : Space => (![g (q 0,q 1) * (-q 1),g (q 0,q 1) * q 0,k (q 0,q 1)] : Space) := by
    ext q i
    fin_cases i <;> simp [g,k,labelCurrent,mul_assoc]
  rw [he]
  exact lap_aux (hg.differentiable one_ne_zero _) hk ht
end Dust.Spectral
