import Ring.GaugeWeak

noncomputable section
namespace Dust.Gauge

/-- The energy error controls the flux defect and the source individually.
No smallness assumption on the error constant is needed for decay. -/
theorem flux_source_decay {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {C S : Space → V} {D F : Fin 3 → Space → V} {η : ℝ}
    (dc : Decays C) (dd : ∀ i, Decays (D i))
    (hbound : ∀ x, (∑ i, ‖D i x - F i x‖^2) + (1 + ‖x‖^2) * ‖S x‖^2 ≤
      η^2 * (energy D x + weight C x)) : (∀ i, Decays (F i)) ∧ Decays S := by
  obtain ⟨N,hN⟩ := dc
  unfold Decays at dd
  choose M hM using dd
  let K := η^2 * ((∑ i, (M i)^2) + N^2)
  have hk : 0 ≤ K := by unfold K; positivity
  have h (x : Space) (r : ℝ)
      (hr : r^2 ≤ (∑ i, ‖D i x - F i x‖^2) + (1 + ‖x‖^2) * ‖S x‖^2) :
      r ≤ Real.sqrt K / (1 + ‖x‖)^2 := by
    have hb : energy D x + weight C x ≤ ((∑ i, (M i)^2) + N^2) / ((1 + ‖x‖)^2)^2 := by
      rw [add_div,Finset.sum_div]
      apply add_le_add
      · exact Finset.sum_le_sum fun i _ => (pow_le_pow_left₀ (norm_nonneg _) (hM i x) 2).trans_eq
          (div_pow _ _ _)
      · exact (div_le_self (sq_nonneg _) (by simp : 1 ≤ 1 + ‖x‖^2)).trans
          ((pow_le_pow_left₀ (norm_nonneg _) (hN x) 2).trans_eq (div_pow _ _ _))
    have hu := (hr.trans (hbound x)).trans (mul_le_mul_of_nonneg_left hb (sq_nonneg η))
    rw [← mul_div_assoc] at hu
    simpa only [Real.sqrt_div hk, Real.sqrt_sq (sq_nonneg (1 + ‖x‖))] using
      (Real.le_sqrt_of_sq_le (show r^2 ≤ K / ((1 + ‖x‖)^2)^2 from hu))
  constructor
  · intro i
    refine ⟨M i + Real.sqrt K, fun x => ?_⟩
    rw [add_div]
    refine (norm_le_insert' _ (D i x)).trans (add_le_add (hM i x) ?_)
    rw [norm_sub_rev]
    apply h
    exact (Finset.single_le_sum (f := fun j => ‖D j x - F j x‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans (le_add_of_nonneg_right (by positivity))
  · refine ⟨Real.sqrt K,fun x => h x _ ?_⟩
    exact (le_mul_of_one_le_left (sq_nonneg _) (by simp : 1 ≤ 1 + ‖x‖^2)).trans
      (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _))

end Dust.Gauge
