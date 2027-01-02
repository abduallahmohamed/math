import Ring.ShellAlgebra

noncomputable section
open Dust.Finite MeasureTheory
open scoped NNReal
namespace Dust.Clock

def modeKernel (w : ℝ → ℝ) (Z : XY → ℂ) (r : ℝ) (y : XY) : ℂ :=
  (w (rad y) : ℂ) * ((Z y - Z (r,0)) / ((r:ℂ) - asC y)^2)

lemma asC_continuous : Continuous asC := by
  have he : asC = fun y => (y.1:ℂ) + y.2 * Complex.I := by
    funext y
    exact (Complex.re_add_im (asC y)).symm
  rw [he]
  fun_prop

lemma axis_dist (r : ℝ) (y : XY) : ‖y - (r,0)‖ ≤ ‖(r:ℂ) - asC y‖ := by
  rw [norm_sub_rev (r:ℂ),Prod.norm_def]
  exact max_le (Complex.abs_re_le_norm (asC y - r)) (Complex.abs_im_le_norm (asC y - r))

lemma axis_radius (r : ℝ) (y : XY) : invRadius (r,0) y = 1 / ‖(r:ℂ) - asC y‖ := by
  rw [norm_sub_rev (r:ℂ)]
  have he : asC y - r = asC (y - (r,0)) := by rfl
  rw [he,asC_norm]
  rfl

theorem Profile.mode_integrable {w : ℝ → ℝ} {Z : XY → ℂ} {r : ℝ} {K : ℝ≥0}
    (h : Profile w) (hZ : LipschitzWith K Z) (hr : 0 < r) (hr2 : r ≤ 2) :
    Integrable (modeKernel w Z r) := by
  have hsup : Function.support (modeKernel w Z r) ⊆ closedRegion 2 := by
    intro y hy
    change y.1^2 + y.2^2 ≤ (2:ℝ)^2
    by_contra! hn
    have hx : 1 ≤ rad y := by
      unfold rad
      exact Real.le_sqrt_of_sq_le (by linarith)
    exact hy (by simp [modeKernel,h.vacuum _ hx])
  have hc := h.cont.comp rad_cont
  obtain ⟨M,hM⟩ := (compact_closedRegion 2).exists_bound_of_continuousOn hc.continuousOn
  have hp : (r,0) ∈ closedRegion 2 := by
    change r^2 + (0:ℝ)^2 ≤ (2:ℝ)^2
    nlinarith
  have hm : Measurable (modeKernel w Z r) := by
    have hw := h.cont
    have hd := rad_cont
    have hz := hZ.continuous
    have ha := asC_continuous
    unfold modeKernel
    fun_prop
  apply (integrableOn_iff_integrable_of_support_subset hsup).mp
  refine ((invRadius_L1 (by norm_num : (0:ℝ) < 2) hp).1.const_mul (M*K)).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_closedRegion 2)] with y hy
  rw [modeKernel,norm_mul,Complex.norm_real,norm_div,norm_pow,axis_radius]
  have hmk : 0 ≤ M := (norm_nonneg _).trans (hM y hy)
  have hb := (hZ.norm_sub_le y (r,0)).trans
    (mul_le_mul_of_nonneg_left (axis_dist r y) K.coe_nonneg)
  refine (mul_le_mul (hM y hy) (div_le_div_of_nonneg_right hb (sq_nonneg _))
    (by positivity) hmk).trans ?_
  change M * ((K:ℝ) * ‖(r:ℂ) - asC y‖ / ‖(r:ℂ) - asC y‖ ^ 2) ≤ _
  by_cases he : ‖(r:ℂ) - asC y‖ = 0
  · simp [he]
  apply le_of_eq
  field_simp

end Dust.Clock
