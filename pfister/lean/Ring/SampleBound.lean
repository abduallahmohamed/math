import Ring.LabelIntegrable

noncomputable section
open MeasureTheory Real Set
namespace Dust.Finite
variable {u : XY → XY} {s : Set XY} {k : NNReal} {ε : ℝ}

structure SampleBound (u : XY → XY) (s : Set XY) (U : XY → Scalar) (C : ℝ) : Prop where
  pos : 0 ≤ C
  meas : ∀ p, Measurable (fun q => sample (deform u) U q p)
  bound : ∀ p ∈ closedRegion 3, ∀ q ∈ s, q ≠ p →
    ‖sample (deform u) U q (deform u p)‖ ≤ C * invRadius (deform u q) (deform u p)

theorem LocalChart.ring_sample (h : LocalChart u k s) (he : 0 < ε) (he' : ε ≤ 1/24)
    {a b : ℝ} (hu : a^2+b^2 ≤ 1) : SampleBound u s (radialPart ε a b) (2*π) := by
  refine ⟨by positivity,?_,?_⟩
  · intro p
    exact ((label_force_meas h.forward.continuous.measurable a b ε).comp_measurable
      (measurable_id.prodMk (measurable_const (a := p)))).measurable
  intro p hp q hq hn
  have hr := weight_positive he.le he' (p := deform u p) (h.image_small hp).le
  unfold radialWeight at hr
  have hv : 1/2 ≤ 1+ε*(deform u q).1+ε*((deform u p).1-(deform u q).1) := by linarith
  unfold invRadius
  rw [← mul_div_assoc,mul_one]
  exact force_bound he (weight_positive he.le he' (h.image_source q hq)) hv hu
    (away_sq (h.left.injective.ne hn.symm))

theorem LocalChart.log_sample (h : LocalChart u k s) :
    SampleBound u s (fun _ => flatX) 1 ∧ SampleBound u s (fun _ => flatZ) 1 := by
  have hm := h.forward.continuous.measurable
  have aux (x z t : ℝ) (hd : 0 < x^2+z^2) (h : t^2 ≤ x^2+z^2) :
      ‖t/(x^2+z^2)‖ ≤ 1 * (1 / √(x^2+z^2)) := by
    rw [norm_div,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hd,one_mul]
    have hl := Real.sq_sqrt hd.le
    have hp := Real.sqrt_pos.mpr hd
    have hu : |t| ≤ √(x^2+z^2) := by nlinarith [sq_abs t]
    rw [div_le_div_iff₀ hd hp,one_mul]
    nlinarith [mul_le_mul_of_nonneg_right hu hp.le]
  constructor
  · refine ⟨zero_le_one,by intro p; unfold sample flatX; fun_prop,?_⟩
    intro p _ q _ hn
    exact aux _ _ _ (away_sq (h.left.injective.ne hn.symm)) (le_add_of_nonneg_right (sq_nonneg _))
  · refine ⟨zero_le_one,by intro p; unfold sample flatZ; fun_prop,?_⟩
    intro p _ q _ hn
    exact aux _ _ _ (away_sq (h.left.injective.ne hn.symm)) (le_add_of_nonneg_left (sq_nonneg _))

end Dust.Finite
