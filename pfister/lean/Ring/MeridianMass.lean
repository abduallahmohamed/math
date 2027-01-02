import Ring.TrialTube
noncomputable section
open Dust.Finite Dust.Clock Real Set MeasureTheory
namespace Dust.Spectral

def meridian (ε : ℝ) (W : XY → XY) (a : XY) : XY :=
  (1,0) + ε • deform W a

lemma meridian_deriv {W : XY → XY} (hw : BaselineChart W) (ε : ℝ) (a : XY) :
    HasFDerivAt (meridian ε W) (ε • fderiv ℝ (deform W) a) a :=
  (((hw.small.forward.differentiable one_ne_zero a).hasFDerivAt.const_smul ε).const_add
    ((1,0) : XY))

theorem meridian_integral {W : XY → XY} (hw : BaselineChart W) {ε : ℝ} (he : 0 < ε)
    (f : XY → ℝ) :
    (∫ p, f p) = ∫ a, ε^2 * (fderiv ℝ (deform W) a).det * f (meridian ε W a) := by
  have hb : Function.Bijective (meridian ε W) := by
    constructor
    · intro a b h
      apply hw.small.left.injective
      have hh : ε • deform W a = ε • deform W b := add_left_cancel (a := ((1,0):XY)) h
      simpa only [inv_smul_smul₀ he.ne'] using congrArg (fun v : XY => ε⁻¹ • v) hh
    · intro p
      obtain ⟨a,ha⟩ := hw.small.right.surjective (ε⁻¹ • (p - (1,0)))
      exact ⟨a,by rw [meridian,ha,smul_inv_smul₀ he.ne',add_sub_cancel]⟩
  have hd (a : XY) : (ε • fderiv ℝ (deform W) a).det =
      ε^2 * (fderiv ℝ (deform W) a).det := by
    simp only [det_xy,smul_apply,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ
    (fun a _ => (meridian_deriv hw ε a).hasFDerivWithinAt) hb.1.injOn f
  simpa only [image_univ,hb.2.range_eq,setIntegral_univ,hd,smul_eq_mul,
    abs_of_pos (mul_pos (sq_pos_of_pos he) (hw.small.positive _))] using h

def atMeridian (ε : ℝ) (W : XY → XY) (a : XY) : Space :=
  ![1 + ε * (deform W a).1,0,ε * (deform W a).2]

lemma meridian_positive {W : XY → XY} (hw : BaselineChart W)
    {ε : ℝ} (he : ε ∈ Ioc (0:ℝ) (1/24)) {a : XY} (ha : rad a ≤ 3) :
    0 < 1 + ε * (deform W a).1 := by
  apply scaled_positive he
  exact inside_of_fixed hw.small.left.injective (fun p h => by simp [deform,hw.outside p h]) ha

lemma meridian_label {W : XY → XY} (hw : BaselineChart W)
    {ε : ℝ} (he : ε ∈ Ioc (0:ℝ) (1/24)) {a : XY} (ha : 0 < 1 + ε * (deform W a).1) :
    sectionAt ε (revolve ε (undo W) (atMeridian ε W a)) = a := by
  have hp : 0 < 1 + ε * a.1 := by
    by_cases h : 3 < rad a
    · simpa [deform,hw.outside a h] using ha
    exact scaled_positive he (le_of_not_gt h)
  have hh : atMeridian ε W a =
      cylinder ![1 + ε * (deform W a).1,ε * (deform W a).2] 0 := by
    ext i
    fin_cases i <;> simp [atMeridian,cylinder]
  rw [hh,revolve_cylinder he.1 _ _ ha,hw.small.left a,sectionAt_cylinder he.1 a hp]
end Dust.Spectral
