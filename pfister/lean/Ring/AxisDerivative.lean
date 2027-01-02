import Ring.PairGravity

noncomputable section
open MeasureTheory Dust.Finite Set Filter Topology
open scoped NNReal
namespace Dust.Clock
variable {w : ℝ → ℝ} {Z : XY → ℂ} {K : ℝ≥0} {r t : ℝ}

def gap (Z : XY → ℂ) (r t : ℝ) (y : XY) :=
  (r:ℂ) - asC y - t * (Z y - Z (r,0))

def axisForce (w : ℝ → ℝ) (Z : XY → ℂ) (r t : ℝ) :=
  ∫ y : XY, (w (rad y):ℂ) * (gap Z r t y)⁻¹

lemma gap_bound (hz : LipschitzWith K Z) (ht : |t| * K < 1/2) (y : XY) :
    ‖(r:ℂ) - asC y‖ ≤ 2 * ‖gap Z r t y‖ := by
  have hb := (hz.norm_sub_le y (r,0)).trans
    (mul_le_mul_of_nonneg_left (axis_dist r y) K.coe_nonneg)
  have hu := norm_sub_norm_le ((r:ℂ) - asC y) ((t:ℂ) * (Z y - Z (r,0)))
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs] at hu
  unfold gap
  linarith [mul_le_mul_of_nonneg_left hb (abs_nonneg t),
    mul_le_mul_of_nonneg_right ht.le (norm_nonneg ((r:ℂ)-asC y))]

lemma Profile.axis_integrable (h : Profile w) (hr : r ∈ Ioc (0:ℝ) 2) :
    Integrable (fun y => (w (rad y):ℂ) * ((r:ℂ) - asC y)⁻¹) := by
  have hs : Function.support (fun y => (w (rad y):ℂ) * ((r:ℂ) - asC y)⁻¹) ⊆ closedRegion 2 := by
    intro y hy
    change y.1^2+y.2^2 ≤ (2:ℝ)^2
    by_contra! hn
    have hx : 1 ≤ rad y := Real.le_sqrt_of_sq_le (by linarith)
    exact hy (by simp [h.vacuum _ hx])
  have hc := h.cont.comp rad_cont
  obtain ⟨M,hM⟩ := (compact_closedRegion 2).exists_bound_of_continuousOn hc.continuousOn
  have hp : (r,0) ∈ closedRegion 2 := by
    change r^2 + (0:ℝ)^2 ≤ (2:ℝ)^2
    nlinarith [hr.1,hr.2]
  apply (integrableOn_iff_integrable_of_support_subset hs).mp
  apply ((invRadius_L1 (by norm_num : (0:ℝ) < 2) hp).1.const_mul M).mono'
  · have hw := h.cont
    have hd := rad_cont
    have ha := asC_continuous
    exact (by fun_prop : Measurable (fun y => (w (rad y):ℂ) * ((r:ℂ) - asC y)⁻¹)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (measurableSet_closedRegion 2)] with y hy
  rw [norm_mul,Complex.norm_real,norm_inv,axis_radius,one_div]
  exact mul_le_mul_of_nonneg_right (hM y hy) (by positivity)

theorem Profile.axis_derivative (h : Profile w) (hz : LipschitzWith K Z)
    (hr : r ∈ Ioc (0:ℝ) 2) :
    HasDerivAt (axisForce w Z r) (∫ y, modeKernel w Z r y) 0 := by
  let F := fun (t : ℝ) (y : XY) => (w (rad y):ℂ) * (gap Z r t y)⁻¹
  let D := fun (t : ℝ) (y : XY) => (w (rad y):ℂ) * ((Z y - Z (r,0)) / gap Z r t y ^ 2)
  have he : D 0 = modeKernel w Z r := by ext y : 1; simp [D,gap,modeKernel]
  have hs : {t : ℝ | |t| * K < 1/2} ∈ 𝓝 (0:ℝ) :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp)
  have hF : ∀ᶠ t in 𝓝 (0:ℝ), AEStronglyMeasurable (F t) volume := by
    have hw := h.cont
    have hd := rad_cont
    have ha := asC_continuous
    have hx := hz.continuous
    apply Eventually.of_forall
    intro t
    apply Measurable.aestronglyMeasurable
    unfold F gap
    fun_prop
  have hi : Integrable (F 0) := by simpa [F,gap] using h.axis_integrable hr
  have hd : Integrable (D 0) := he.symm ▸ h.mode_integrable hz hr.1 hr.2
  have hn (y : XY) (hy : y ≠ (r,0)) : (r:ℂ) - asC y ≠ 0 := by
    intro ht
    have hh := axis_dist r y
    rw [ht,norm_zero] at hh
    exact hy (sub_eq_zero.mp (norm_le_zero_iff.mp hh))
  have hne (y : XY) (hy : y ≠ (r,0)) (t : ℝ) (ht : |t| * K < 1/2) : gap Z r t y ≠ 0 := by
    intro ht'
    have hh := gap_bound (r := r) hz ht y
    rw [ht',norm_zero,mul_zero] at hh
    exact hn y hy (norm_le_zero_iff.mp hh)
  rw [← he]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    hs hF hi hd.aestronglyMeasurable ?_ (hd.norm.const_mul 4) ?_).2
  · filter_upwards [Measure.ae_ne volume (r,0)] with y hy
    intro t ht
    have hp := norm_pos_iff.mpr (hne y hy t ht)
    have hq := norm_pos_iff.mpr (hn y hy)
    have hb := gap_bound (r := r) hz ht y
    rw [he]
    simp only [D,modeKernel,norm_mul,norm_div,norm_pow]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left (show ‖(r:ℂ) - asC y‖^2 ≤ 4*‖gap Z r t y‖^2 by nlinarith)
      (show 0 ≤ ‖(w (rad y):ℂ)‖ * ‖Z y - Z (r,0)‖ by positivity)]
  · filter_upwards [Measure.ae_ne volume (r,0)] with y hy
    intro t ht
    have ht' : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 t := by
      change HasDerivAt (⇑Complex.ofRealCLM) 1 t
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t))
    have hx : HasDerivAt (fun t => gap Z r t y) (-(Z y - Z (r,0))) t := by
      simpa [gap] using ((ht'.mul_const (Z y - Z (r,0))).const_sub ((r:ℂ)-asC y))
    simpa [F,D] using (hx.inv (hne y hy t ht)).const_mul (w (rad y):ℂ)

end Dust.Clock
