import Ring.ReducedPrincipal

noncomputable section
namespace Dust.Spectral
variable {U : Metric} {I : Tensor}
variable (hu : ∀ x i j, U x i j = U x j i) (hi : ∀ i j, I i j = I j i)

include hu in
theorem metricTraceD2_symm (I : Tensor) (i j : Index) (x : Space) :
    metricTraceD2 U I i j x = metricTraceD2 U I j i x := by
  unfold metricTraceD2
  rw [show (fun y => U y i j) = (fun y => U y j i) from funext fun y => hu y i j]

include hu in
private lemma d_symm (d i j : Index) (x : Space) :
    metricD U d i j x = metricD U d j i x := by
  unfold metricD
  rw [show (fun y => U y i j) = (fun y => U y j i) from funext fun y => hu y i j]

include hu in
private lemma slot_symm (l b c : Index) (x : Space) :
    lowerSlot U l b c x = lowerSlot U l c b x := by
  unfold lowerSlot
  rw [d_symm hu l b c,add_comm]

include hu hi in
private lemma slope_symm (d a l : Index) (x : Space) :
    invSlope U I d a l x = invSlope U I d l a x := by
  simp only [invSlope,Finset.mul_sum,neg_inj]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [hi a i,hi j l,show (fun y => U y i j) = (fun y => U y j i) from funext fun y => hu y i j]
  ring

private lemma swap_pairs (F : Index → Index → Index → Index → ℝ) :
    (∑ a, ∑ l, ∑ i, ∑ j, F a l i j) = ∑ i, ∑ j, ∑ a, ∑ l, F a l i j := by
  have h (G : Index → Index → Index → ℝ) :
      (∑ a, ∑ i, ∑ j, G a i j) = ∑ i, ∑ j, ∑ a, G a i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  simp_rw [h (F _)]
  exact h (fun a i j => ∑ l, F a l i j)

include hi in
private lemma slope_contract (U : Metric) (b c : Index) (x : Space) :
    (∑ a, ∑ l, invSlope U I c a l x * metricD U b a l x) =
      ∑ a, ∑ l, invSlope U I b a l x * metricD U c a l x := by
  simp only [invSlope,metricD,neg_mul,Finset.sum_neg_distrib,Finset.mul_sum,Finset.sum_mul,neg_inj]
  rw [swap_pairs]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_
  rw [hi a i,hi j l]
  ring

include hu hi in
private lemma slope_lower (b c : Index) (x : Space) :
    (∑ a, ∑ l, invSlope U I c a l x * lowerSlot U l b a x) =
      (∑ a, ∑ l, invSlope U I c a l x * metricD U b a l x) / 2 := by
  have h : (∑ a, ∑ l, invSlope U I c a l x * lowerSlot U l b a x) =
      ∑ a, ∑ l, invSlope U I c a l x * lowerSlot U a b l x := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => by rw [slope_symm hu hi c a l]
  apply (eq_div_iff (by norm_num : (2:ℝ) ≠ 0)).mpr
  rw [mul_two]
  nth_rw 2 [h]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_
  unfold lowerSlot
  rw [d_symm hu b l a,d_symm hu a l b,d_symm hu l a b]
  ring


include hu hi in
private lemma slope_sum (b c : Index) (x : Space) :
    (∑ a, ∑ l, slopePair U I a l b c x) = ∑ a, ∑ l, slopePair U I a l c b x := by
  have h (d e : Index) :
      (∑ a, ∑ l, invSlope U I d a l x * gaugeSlot U l a e x) =
        ∑ a, ∑ l, invSlope U I d a l x * gaugeSlot U a l e x := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => by rw [slope_symm hu hi d a l]
  simp only [slopePair,Finset.sum_sub_distrib,← Finset.sum_div,Finset.sum_add_distrib,
    slot_symm hu _ b c,slope_lower hu hi,h]
  rw [slope_contract hi U b c]
  ring

include hu in
private lemma gamma_symm (I : Tensor) (b c : Index) (x : Space) :
    gammaProducts U I b c x = gammaProducts U I c b x := by
  have h (a) : slotGamma U I a b c x = slotGamma U I a c b x := by
    simp only [slotGamma,slot_symm hu _ b c]
  simp only [gammaProducts,Finset.sum_sub_distrib,h]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => mul_comm _ _

include hu hi in
theorem quadRic_symm (i j : Index) (x : Space) :
    quadRic U I i j x = quadRic U I j i x := by
  unfold quadRic
  rw [slope_sum hu hi i j,gamma_symm hu I i j,add_comm (gaugeProducts U I i j x)]

end Dust.Spectral
