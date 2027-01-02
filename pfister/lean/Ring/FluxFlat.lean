import Ring.FluxModel
noncomputable section
namespace Dust.Spectral

lemma jetTrace_flat (P : fluxData) :
    matContract flatCoeff.1 (jetSym flatCoeff P) = ∑ j : Fin 3, jetD P j.succ j.succ := by
  simp [matContract, flatCoeff, Dust.flat, ite_mul]
  rw [Fin.sum_univ_succ]
  simp [jetSym, jetCov, jetD]

lemma jetLift_flat (P : fluxData) (i : Fin 3) (b : Index) :
    jetLift flatCoeff P i.succ b =
      (jetD P i.succ b + jetD P b i.succ) / 2 * Dust.flat b b -
      ((∑ j : Fin 3, jetD P j.succ j.succ) / 2) * Dust.flat i.succ b := by
  rw [jetLift, jetTrace_flat]
  simp [flatCoeff, Dust.flat, ite_mul, mul_ite, jetSym, jetCov]

lemma jetFlux_flat (P : fluxData) (i : Fin 3) : jetFlux flatCoeff P i = P.2 i := by
  ext b
  change (2 * Dust.flat b b) * jetLift flatCoeff P i.succ b -
    (jetD P b i.succ - if i.succ = b then ∑ j : Fin 3, jetD P j.succ j.succ else 0) = _
  rw [jetLift_flat]
  cases b using Fin.cases with
  | zero => simp [Dust.flat, jetD]; ring
  | succ b =>
    by_cases h : i = b
    · subst b
      simp [Dust.flat, jetD]
      ring
    simp [Dust.flat, jetD, h]
    ring

lemma jetSource_flat (P : fluxData) : jetSource flatCoeff P = 0 := by
  ext b
  simp [jetSource, flatCoeff]

theorem jetError_flat (P : fluxData) : jetError flatCoeff P = 0 := by
  simp [jetError, jetFlux_flat, jetSource_flat]

end Dust.Spectral
