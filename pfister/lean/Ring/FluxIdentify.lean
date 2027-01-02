import Ring.FluxModel
noncomputable section
open scoped ContDiff Matrix
namespace Dust.Spectral
set_option maxHeartbeats 1100000
variable {F : Dust.Fields} {r : ℝ}
    (hs : ∀ x i j, F.g x i j = F.g x j i)
    (hinv : ∀ x, F.g x * F.gi x = 1)

lemma jetD_eq (F : Dust.Fields) (x : Dust.Gauge.Space) (r : ℝ) (a b : Index) :
    jetD (gaugeData F x r) a b = partialD a (F.gaugeCovector b) (WithLp.ofLp x) := by
  cases a using Fin.cases with
  | zero =>
    have he : spacePart (basis 0) = 0 := by ext i; simp [spacePart,basis]
    simp [jetD,partialD,he]
  | succ i => rfl

lemma jetCov_eq (F : Dust.Fields) (x : Dust.Gauge.Space) (hr : r ≠ 0) (a b : Index) :
    jetCov (gaugeCoeff F x.ofLp r) (gaugeData F x r) a b = F.gaugeDerivative a b x.ofLp := by
  rw [jetCov,jetD_eq,Dust.Fields.gaugeDerivative]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  change r * F.Γ k a b x.ofLp * (r⁻¹ * F.gaugeCovector k x.ofLp) = _
  field_simp

include hs hinv
lemma jetLift_eq (x : Dust.Gauge.Space) (hr : r ≠ 0) (a b : Index) :
    jetLift (gaugeCoeff F x.ofLp r) (gaugeData F x r) a b =
      F.traceLift F.gaugeCorrection a b x.ofLp := by
  let A : Tensor := Matrix.of fun u v => F.gaugeCorrection u v x.ofLp
  have he : jetSym (gaugeCoeff F x.ofLp r) (gaugeData F x r) = A := by
    ext u v
    simp only [jetSym,Matrix.of_apply,jetCov_eq F x hr,A,Dust.Fields.gaugeCorrection]
  have h := congrArg (fun M : Tensor => M a b) (traceLift_matrix hs hinv F.gaugeCorrection x.ofLp)
  rw [jetLift,he]
  refine Eq.trans ?_ h.symm
  simp only [gaugeCoeff,Matrix.mul_apply,Matrix.sub_apply,Matrix.smul_apply,
    Matrix.transpose_apply,smul_eq_mul,Finset.sum_mul,A]
  rw [Finset.sum_comm]


lemma jetFlux_eq (x : Dust.Gauge.Space) (hr : r ≠ 0) (i : Fin 3) :
    jetFlux (gaugeCoeff F x.ofLp r) (gaugeData F x r) i = asEuclid (correctedFlux F i) x := by
  ext b
  simp only [jetFlux,WithLp.ofLp_toLp,jetLift_eq hs hinv x hr,jetD_eq]
  rfl

lemma jetSource_eq (x : Dust.Gauge.Space) (hr : r ≠ 0) :
    jetSource (gaugeCoeff F x.ofLp r) (gaugeData F x r) = r • asEuclid (connectionSource F) x := by
  ext b
  simp only [jetSource,WithLp.ofLp_toLp,jetLift_eq hs hinv x hr]
  change -(2 * Dust.flat b b) * (∑ a, ∑ c,
    (r * F.Γ a a c x.ofLp * F.traceLift F.gaugeCorrection c b x.ofLp +
      r * F.Γ b a c x.ofLp * F.traceLift F.gaugeCorrection a c x.ofLp)) =
    r * connectionSource F b x.ofLp
  rw [connectionSource,mul_left_comm r]
  simp only [Finset.mul_sum,mul_add,mul_assoc]


def gaugeRadius (x : Dust.Gauge.Space) : ℝ := Real.sqrt (1 + ‖x‖^2)

theorem jet_estimate {η : ℝ} (x : Dust.Gauge.Space)
    (h : ∀ P, jetError (gaugeCoeff F x.ofLp (gaugeRadius x)) P ≤ η^2 * jetEnergy P) :
    let C := asEuclid F.gaugeCovector
    let D := fun i => asEuclid (spaceGrad F.gaugeCovector i)
    let A := fun i => asEuclid (correctedFlux F i)
    let S := asEuclid (connectionSource F)
    (∑ i, ‖D i x - A i x‖^2) + (1 + ‖x‖^2) * ‖S x‖^2 ≤
      η^2 * (Dust.Gauge.energy D x + Dust.Gauge.weight C x) := by
  intro C D A S
  have hr : 0 < gaugeRadius x := by unfold gaugeRadius; positivity
  have he : (gaugeRadius x)^2 = 1 + ‖x‖^2 := Real.sq_sqrt (by positivity)
  specialize h (gaugeData F x (gaugeRadius x))
  unfold jetError jetEnergy at h
  simp_rw [jetFlux_eq hs hinv x hr.ne',jetSource_eq hs hinv x hr.ne'] at h
  change (∑ i, ‖D i x - A i x‖^2) + ‖gaugeRadius x • S x‖^2 ≤
    η^2 * ((∑ i, ‖D i x‖^2) + ‖(gaugeRadius x)⁻¹ • C x‖^2) at h
  simpa only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow,he,
    Dust.Gauge.energy,Dust.Gauge.weight,div_eq_mul_inv,mul_comm] using h

end Dust.Spectral
