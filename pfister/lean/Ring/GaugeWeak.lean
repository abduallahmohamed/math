import Ring.GaugeCutoff

noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace Dust.Gauge
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {C : Space → V} {D F DF : Fin 3 → Space → V}

/-- The divergence equation supplies decay for the sum of flux derivatives.
Only continuity is needed for each individual diagonal derivative. -/
theorem vanishes_weak {η : ℝ} {S : Space → V} (hη : 0 < η) (hsmall : 5 * η < 1)
    (hc : Continuous C) (hdc : ∀ i, Continuous (D i))
    (hfc : ∀ i, Continuous (F i)) (hdfc : ∀ i, Continuous (DF i))
    (dc : Decays C) (dd : ∀ i, Decays (D i))
    (df : ∀ i, Decays (F i)) (hsc : Continuous S) (ds : Decays S)
    (hd : ∀ i x, HasLineDerivAt ℝ C (D i x) x (e i))
    (hF : ∀ i x, HasLineDerivAt ℝ (F i) (DF i x) x (e i))
    (hpde : ∀ x, ∑ i, DF i x = S x)
    (hbound : ∀ x, (∑ i, ‖D i x - F i x‖^2) + (1 + ‖x‖^2) * ‖S x‖^2 ≤
      η^2 * (energy D x + weight C x)) : C = 0 := by
  have hw : Integrable (weight C) := by
    apply (dc.squares hc).mono' (by apply Continuous.aestronglyMeasurable; unfold weight; fun_prop (disch := (intros; positivity)))
    refine Filter.Eventually.of_forall (fun x => ?_)
    unfold weight
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact div_le_self (sq_nonneg _) (by simp)
  have hf (i : Fin 3) : Integrable (flux C i) := by
    refine (mul_integrable (dc.squares hc) i).congr (Filter.Eventually.of_forall ?_)
    intro x
    unfold multiplier flux weight
    ring
  have hdf (i : Fin 3) : Integrable (diffFlux C D i) := by
    have a := mul_integrable (inner_integrable hc (hdc i) dc (dd i)) i
    have b := mul_integrable (mul_integrable (dc.squares hc) i) i
    refine (hw.add ((a.sub b).const_mul 2)).congr (Filter.Eventually.of_forall ?_)
    intro x
    simp only [Pi.add_apply, Pi.sub_apply, multiplier, diffFlux]
    field_simp

  have he : Integrable (energy D) :=
    integrable_finsetSum Finset.univ (fun i _ => (dd i).squares (hdc i))
  have ht (i : Fin 3) : Integrable (transport C F i) := inner_integrable hc (hfc i) dc (df i)
  have hct (i : Fin 3) : Continuous (dTransport C D F DF i) :=
    ((hdc i).inner (hfc i)).add (hc.inner (hdfc i))
  have hi : Integrable (fun x => ∑ i, dTransport C D F DF i x) := by
    have ha := integrable_finsetSum Finset.univ (fun i _ =>
      inner_integrable (hdc i) (hfc i) (dd i) (df i))
    refine (ha.add (inner_integrable hc hsc dc ds)).congr (Filter.Eventually.of_forall ?_)
    intro x
    simp only [dTransport,Pi.add_apply,Finset.sum_add_distrib,← inner_sum,hpde]
  have hzero := integral_div_zero ht hct (fun i x => transport_deriv i x (hd i x) (hF i x)) hi
  have hh := hardy hd hf hdf hw he
  have hbound' (x : Space) :
      energy D x - ∑ i, dTransport C D F DF i x ≤ η * (energy D x + weight C x) := by
    have herr := pointwise_error hη x (S x) (hbound x)
    rw [← hpde, inner_sum] at herr
    simp only [inner_sub_right, real_inner_self_eq_norm_sq, Finset.sum_sub_distrib,
      ← sub_add_eq_sub_sub] at herr
    simpa only [energy, dTransport, Finset.sum_add_distrib, sub_add_eq_sub_sub] using herr
  have h := integral_mono (he.sub hi) ((he.add hw).const_mul η) (fun x => hbound' x)
  simp only [Pi.add_apply, Pi.sub_apply] at h
  rw [integral_sub he hi,hzero,sub_zero,integral_const_mul,integral_add he hw] at h
  ext x
  change C x = 0
  by_contra hx
  have hx' : weight C x ≠ 0 := by
    unfold weight
    exact div_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr hx)) (by positivity)
  have hpos := integral_pos_of_integrable_nonneg_ne_zero
    (f := weight C) (by unfold weight; fun_prop (disch := (intros; positivity))) hw
    (fun y => by change 0 ≤ weight C y; unfold weight; positivity) hx'
  have hE : 0 < ∫ x, energy D x := by linarith
  have hstrict := mul_lt_mul_of_pos_right hsmall hE
  linarith only [hstrict, h, mul_le_mul_of_nonneg_left hh hη.le]

end Dust.Gauge
