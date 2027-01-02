import Ring.FluxModel

noncomputable section
namespace Dust.Spectral

lemma jetD_smul (P : fluxData) (r : ℝ) (a b : Index) :
    jetD (r • P) a b = r * jetD P a b := by
  cases a using Fin.cases <;> simp [jetD]

lemma jetCov_smul (K : fluxCoeff) (P : fluxData) (r : ℝ) (a b : Index) :
    jetCov K (r • P) a b = r * jetCov K P a b := by
  simp only [jetCov,jetD_smul,mul_sub,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  change K.2 k a b * (r * P.1 k) = _
  ring

lemma jetSym_smul (K : fluxCoeff) (P : fluxData) (r : ℝ) (a b : Index) :
    jetSym K (r • P) a b = r * jetSym K P a b := by
  simp only [jetSym,Matrix.of_apply,jetCov_smul]
  ring

lemma jetLift_smul (K : fluxCoeff) (P : fluxData) (r : ℝ) (a b : Index) :
    jetLift K (r • P) a b = r * jetLift K P a b := by
  have hm : matContract K.1 (jetSym K (r • P)) = r * matContract K.1 (jetSym K P) := by
    simp only [matContract,jetSym_smul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  unfold jetLift
  rw [hm,mul_sub]
  congr 1
  · simp only [Finset.mul_sum,jetSym_smul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  · ring

lemma jetFlux_smul (K : fluxCoeff) (P : fluxData) (r : ℝ) (i : Fin 3) :
    jetFlux K (r • P) i = r • jetFlux K P i := by
  ext b
  simp only [jetFlux,WithLp.ofLp_toLp,PiLp.smul_apply,smul_eq_mul,jetLift_smul,jetD_smul,
    ← Finset.mul_sum]
  split <;> ring

lemma jetSource_smul (K : fluxCoeff) (P : fluxData) (r : ℝ) :
    jetSource K (r • P) = r • jetSource K P := by
  ext b
  simp only [jetSource,WithLp.ofLp_toLp,PiLp.smul_apply,smul_eq_mul,jetLift_smul]
  rw [mul_left_comm r]
  congr 1
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  ring

theorem jetError_smul (K : fluxCoeff) (P : fluxData) (r : ℝ) :
    jetError K (r • P) = r^2 * jetError K P := by
  simp only [jetError,jetFlux_smul,jetSource_smul,Prod.smul_snd,Pi.smul_apply,← smul_sub,
    norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,mul_add,Finset.mul_sum]

theorem jetEnergy_smul (P : fluxData) (r : ℝ) :
    jetEnergy (r • P) = r^2 * jetEnergy P := by
  simp only [jetEnergy,Prod.smul_snd,Prod.smul_fst,Pi.smul_apply,norm_smul,mul_pow,
    Real.norm_eq_abs,sq_abs,mul_add,Finset.mul_sum]

end Dust.Spectral
