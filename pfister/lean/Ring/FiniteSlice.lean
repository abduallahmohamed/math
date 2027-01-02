import Ring.ChartReplace
import Ring.WeightedSlice

noncomputable section
open Dust.Finite Dust.Clock Real Set MeasureTheory
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 1000000

lemma slice_meridian_deriv {W : XY → XY} (hd : ContDiff ℝ 1 (deform W)) (ε : ℝ) (a : XY) :
    HasFDerivAt (meridian ε W) (ε • fderiv ℝ (deform W) a) a :=
  (((hd.differentiable one_ne_zero a).hasFDerivAt.const_smul ε).const_add
    ((1,0) : XY))

theorem slice_meridian_integral {W : XY → XY} (hw : ChartOK W) (hD : ContDiff ℝ 1 (deform W)) {ε : ℝ} (he : 0 < ε)
    (f : XY → ℝ) :
    (∫ p, f p) = ∫ a, |ε^2 * (fderiv ℝ (deform W) a).det| * f (meridian ε W a) := by
  have hb : Function.Bijective (meridian ε W) := by
    constructor
    · intro a b h
      apply hw.1.1
      have hh : ε • deform W a = ε • deform W b := add_left_cancel (a := ((1,0):XY)) h
      simpa only [inv_smul_smul₀ he.ne'] using congrArg (fun v : XY => ε⁻¹ • v) hh
    · intro p
      obtain ⟨a,ha⟩ := hw.1.2 (ε⁻¹ • (p - (1,0)))
      exact ⟨a,by rw [meridian,ha,smul_inv_smul₀ he.ne',add_sub_cancel]⟩
  have hd (a : XY) : (ε • fderiv ℝ (deform W) a).det =
      ε^2 * (fderiv ℝ (deform W) a).det := by
    simp only [det_xy,smul_apply,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ
    (fun a _ => (slice_meridian_deriv hD ε a).hasFDerivWithinAt) hb.1.injOn f
  simpa only [image_univ,hb.2.range_eq,setIntegral_univ,hd,smul_eq_mul] using h

lemma slice_meridian_positive {W : XY → XY} (hw : ChartOK W)
    {ε : ℝ} (he : ε ∈ Ioc (0:ℝ) (1/24)) {a : XY} (ha : rad a ≤ 3) :
    0 < 1 + ε * (deform W a).1 := by
  apply scaled_positive he
  exact inside_of_fixed hw.1.1 (fun p h => by simp [deform,hw.2 p h]) ha

lemma slice_meridian_label {W : XY → XY} (hw : ChartOK W)
    {ε : ℝ} (he : ε ∈ Ioc (0:ℝ) (1/24)) {a : XY} (ha : 0 < 1 + ε * (deform W a).1) :
    sectionAt ε (revolve ε (undo W) (atMeridian ε W a)) = a := by
  have hp : 0 < 1 + ε * a.1 := by
    by_cases h : 3 < rad a
    · simpa [deform,hw.2 a h] using ha
    exact scaled_positive he (le_of_not_gt h)
  have hh : atMeridian ε W a =
      cylinder ![1 + ε * (deform W a).1,ε * (deform W a).2] 0 := by
    ext i
    fin_cases i <;> simp [atMeridian,cylinder]
  rw [hh,revolve_cylinder he.1 _ _ ha,show undo W (deform W a) = a from Function.leftInverse_invFun hw.1.1 a,sectionAt_cylinder he.1 a hp]

theorem slice_mass_finite {ε : ℝ} (he : ε ∈ Ioc (0:ℝ) (1/24)) {W : XY → XY}
    (hw : ChartOK W) (hd : ContDiff ℝ 1 (deform W))
    (hpos : ∀ p, rad p < 1 → 0 < areaAt W p) {ρ : XY → ℝ} (hv : ∀ a, 1 ≤ rad a → ρ a = 0)
    {k : Space → ℝ} {K : XY → ℝ} (hk : ∀ a, rad a < 1 → k (atMeridian ε W a) = K a) :
    (∫ p in {p : XY | 0 < p.1}, p.1 *
      (spatialDensity ε (revolve ε (undo W)) ρ ![p.1,0,p.2] * k ![p.1,0,p.2])) =
    ∫ a, ρ a * (K a * (1 + ε * (deform W a).1) * ε^2 * (fderiv ℝ (deform W) a).det) := by
  rw [← integral_indicator (measurableSet_lt measurable_const measurable_fst),
    slice_meridian_integral hw hd he.1]
  apply integral_congr_ae
  filter_upwards with a
  have ha : meridian ε W a = (1 + ε * (deform W a).1, ε * (deform W a).2) := by
    ext <;> simp [meridian]
  rw [ha]
  by_cases hp : 0 < 1 + ε * (deform W a).1
  · rw [indicator_of_mem (show (1 + ε * (deform W a).1, ε * (deform W a).2) ∈
        {p : XY | 0 < p.1} from hp)]
    change _ * ((1 + ε * (deform W a).1) *
      (ρ (sectionAt ε (revolve ε (undo W) (atMeridian ε W a))) * k (atMeridian ε W a))) = _
    rw [slice_meridian_label hw he hp]
    rcases lt_or_ge (rad a) 1 with h|h
    · rw [hk a h, abs_of_pos (mul_pos (sq_pos_of_pos he.1) (show 0 < (fderiv ℝ (deform W) a).det from hpos a h))]
      ring
    · simp [hv a h]
  · have h : 1 ≤ rad a := le_of_not_gt fun h => hp (slice_meridian_positive hw he (by linarith))
    rw [indicator_of_notMem (show (1 + ε * (deform W a).1, ε * (deform W a).2) ∉
      {p : XY | 0 < p.1} from hp),hv a h,mul_zero,zero_mul]

variable {ε : ℝ} {W : XY → XY}

theorem finite_weighted_slice (he : ε ∈ Ioc (0:ℝ) (1/24)) (hw : ChartOK W)
    (hd : ContDiff ℝ 1 (deform W)) (hp : ∀ p, rad p < 1 → 0 < areaAt W p)
    (g : Space → ℝ) (hg : ∀ θ x, g (spin θ x) = g x) :
    (∫ y, limitDensity ε W y * g y) =
      π * (∫ a, density a * g (atMeridian ε W a)) := by
  have hv (a : XY) (ha : 1 ≤ rad a) : limitLabel ε W a = 0 := by
    have hz : density a = 0 := normalizedWeight_spec.1.vacuum _ ha
    simp [limitLabel,hz]
  rw [cyl_integral_all (f:=fun y => limitDensity ε W y * g y)
    (fun θ x => by rw [limit_axial,hg])]
  unfold limitDensity
  rw [slice_mass_finite he hw hd hp hv (k:=g) (K:=fun a => g (atMeridian ε W a)) (fun _ _ => rfl)]
  rw [mul_comm 2 π,mul_assoc,← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with a

  rcases lt_or_ge (rad a) 1 with ha|ha
  · have hr : 0 < radiusAt ε W a := slice_meridian_positive hw he (by linarith)
    have hj : 0 < areaAt W a := hp a ha
    change 2 * (limitLabel ε W a * (g (atMeridian ε W a) * radiusAt ε W a *
      ε^2 * areaAt W a)) = _
    unfold limitLabel
    have := he.1
    field_simp
  · have hz : density a = 0 := normalizedWeight_spec.1.vacuum _ ha
    simp [hv a ha,hz]

end Dust.Spectral.Spatial
