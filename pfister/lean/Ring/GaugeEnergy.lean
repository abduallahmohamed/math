import Ring.Gauge

noncomputable section
open scoped RealInnerProductSpace
namespace Dust.Gauge

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def guardFlux (C : Space → V) (F : Fin 3 → Space → V) (i : Fin 3) (x : Space) :=
  transport C F i x + flux C i x / 3

def guardDiv (C : Space → V) (D F DF : Fin 3 → Space → V) (i : Fin 3) (x : Space) :=
  dTransport C D F DF i x + diffFlux C D i x / 3

variable {C S : Space → V} {D F DF : Fin 3 → Space → V}

/-- Adding one third of the Hardy flux absorbs the gauge error pointwise. -/
theorem energy_positive (hpde : ∀ x, ∑ i, DF i x = S x)
    (hbound : ∀ x, (∑ i, ‖D i x - F i x‖^2) + (1 + ‖x‖^2) * ‖S x‖^2 ≤
      (1/10 : ℝ)^2 * (energy D x + weight C x)) (x : Space) :
    energy D x + weight C x ≤ 20 * ∑ i, guardDiv C D F DF i x := by
  have ht : energy D x - ∑ i, dTransport C D F DF i x ≤
      (1/10 : ℝ) * (energy D x + weight C x) := by
    have herr := pointwise_error (by norm_num : (0:ℝ) < 1/10) x (S x) (hbound x)
    rw [← hpde, inner_sum] at herr
    simp only [inner_sub_right, real_inner_self_eq_norm_sq, Finset.sum_sub_distrib,
      ← sub_add_eq_sub_sub] at herr
    simpa only [energy, dTransport, Finset.sum_add_distrib, sub_add_eq_sub_sub] using herr
  have he : 0 ≤ energy D x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hw : 0 ≤ weight C x := by unfold weight; positivity
  simp only [guardDiv, Finset.sum_add_distrib, ← Finset.sum_div]
  linarith only [he,hw,ht,hardy_pointwise C D x]

omit [InnerProductSpace ℝ V] in
private lemma hardy_flux_sq (C : Space → V) (i : Fin 3) (x : Space) :
    (flux C i x)^2 ≤ ‖C x‖^2 * weight C x := by
  have hx : (x i)^2 ≤ 1 + ‖x‖^2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le x i) 2
    rw [Real.norm_eq_abs,sq_abs] at h
    linarith
  have hw : 0 ≤ weight C x := by unfold weight; positivity
  have h : (x i)^2 * weight C x ≤ ‖C x‖^2 := by
    refine (mul_le_mul_of_nonneg_right hx hw).trans_eq ?_
    unfold weight
    exact mul_div_cancel₀ _ (by positivity)
  rw [flux,mul_pow,sq (weight C x),← mul_assoc]
  exact mul_le_mul_of_nonneg_right h hw

theorem energy_transport (hpde : ∀ x, ∑ i, DF i x = S x)
    (hbound : ∀ x, (∑ i, ‖D i x - F i x‖^2) + (1 + ‖x‖^2) * ‖S x‖^2 ≤
      (1/10 : ℝ)^2 * (energy D x + weight C x)) (i : Fin 3) (x : Space) :
    (guardFlux C F i x)^2 ≤ (1000 * ‖C x‖^2) * (∑ j, guardDiv C D F DF j x) := by
  have ht : (transport C F i x)^2 ≤ ‖C x‖^2 * ‖F i x‖^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (C x) (F i x)) 2
    rwa [sq_abs,mul_pow] at h
  have he : ‖D i x‖^2 ≤ energy D x :=
    Finset.single_le_sum (f := fun j => ‖D j x‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have herr : ‖D i x - F i x‖^2 ≤ (1/10 : ℝ)^2 * (energy D x + weight C x) :=
    (Finset.single_le_sum (f := fun j => ‖D j x - F j x‖^2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)).trans ((le_add_of_nonneg_right (by positivity)).trans (hbound x))
  have hf : ‖F i x‖^2 ≤ 2 * ‖D i x‖^2 + 2 * ‖D i x - F i x‖^2 := by
    have h := norm_le_insert' (F i x) (D i x)
    rw [norm_sub_rev] at h
    linarith only [pow_le_pow_left₀ (norm_nonneg _) h 2, sq_nonneg (‖D i x‖ - ‖D i x - F i x‖)]
  have hw : 0 ≤ weight C x := by unfold weight; positivity
  calc
    _ ≤ ‖C x‖^2 * (2 * ‖F i x‖^2 + 2 * weight C x) := by
      unfold guardFlux
      linarith only [ht,hardy_flux_sq C i x,sq_nonneg (transport C F i x - flux C i x / 3),
        sq_nonneg (flux C i x)]
    _ ≤ ‖C x‖^2 * (1000 * ∑ j, guardDiv C D F DF j x) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      linarith only [energy_positive hpde hbound x,hf,herr,he,hw,sq_nonneg ‖D i x‖]
    _ = _ := by ring

end Dust.Gauge
