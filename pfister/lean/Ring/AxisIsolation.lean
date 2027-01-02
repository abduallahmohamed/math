import Ring.SliceStar
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section
open Real Filter Topology
namespace Dust
set_option maxHeartbeats 800000

lemma perturb_lower {a : ℝ} (ha : |a| ≤ 1/8) (s t : ℝ) :
    -(s^2+t^2)/16 ≤ a*s*t := by
  have hb : |a*s*t| ≤ (1/8:ℝ) * ((s^2+t^2)/2) := by
    rw [abs_mul, abs_mul, mul_assoc]
    refine mul_le_mul ha ?_ (by positivity) (by positivity)
    nlinarith [sq_nonneg (|s|-|t|),sq_abs s,sq_abs t]
  linarith [neg_le_abs (a*s*t)]

lemma pairing_lower {g : Tensor} (hg : ∀ i j, |g i j - flat i j| ≤ 1/8) (v : Vec) :
    -(∑ i : Index, v i ^ 2)/2 ≤ pairing g v v - pairing flat v v := by
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => perturb_lower (hg i j) (v i) (v j)))
  simp only [sub_mul,Finset.sum_sub_distrib,← Finset.sum_div,Finset.sum_neg_distrib,
    Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
  unfold pairing
  apply le_trans _ ht
  norm_num [Index,← Finset.mul_sum]
  ring_nf
  exact le_rfl

theorem small_signature {F : Fields} (hg : ∀ x i j, |F.g x i j - flat i j| ≤ 1/8) :
    (∀ x, F.g x 0 0 < 0) ∧
    ∀ x (v : Vec), v 0 = 0 → v ≠ 0 → 0 < pairing (F.g x) v v := by
  constructor
  · intro x
    have ht := (abs_le.mp (hg x 0 0)).2
    simp only [flat,ite_true] at ht
    linarith
  intro x v hv hn
  have hf : pairing flat v v = ∑ i : Index, v i ^ 2 := by
    unfold pairing
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · by_cases hi : i = 0
      · simp [hi,hv]
      · simp [flat,hi,sq]
    intro j _ hj
    simp [flat,Ne.symm hj]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have hp : 0 < ∑ j : Index, v j ^ 2 := Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
  linarith [pairing_lower (hg x) v]

lemma pairing_basis (g : Tensor) (i j : Index) : pairing g (basis i) (basis j) = g i j := by
  simp [pairing,basis,Pi.single_apply]

lemma pairing_neg_right (g : Tensor) (v w : Vec) :
    pairing g v (-w) = -pairing g v w := by
  simp [pairing,Finset.sum_neg_distrib]

lemma axis_quarter (x : Space) (hx : x 0 = 0) (hy : x 1 = 0) : spin (π/2) x = x := by
  funext i
  fin_cases i <;> simp [spin,rotation,xy,hx,hy]

lemma quarter_basis :
    liftSpin (π/2) (basis 1) = basis 2 ∧ liftSpin (π/2) (basis 2) = -basis 1 ∧
    liftSpin (π/2) (basis 0) = basis 0 ∧ liftSpin (π/2) (basis 3) = basis 3 := by
  refine ⟨?_,?_,?_,?_⟩ <;> funext i <;> fin_cases i <;>
    norm_num [basis,liftSpin,spacePart,spin,rotation,xy,Pi.single_apply]

theorem axis_isotropic {F : Fields}
    (hs : ∀ θ x v w, pairing (F.g (spin θ x)) (liftSpin θ v) (liftSpin θ w) =
      pairing (F.g x) v w)
    (hg : ∀ x i j, F.g x i j = F.g x j i)
    (x : Space) (hx : x 0 = 0) (hy : x 1 = 0) :
    F.g x 1 1 = F.g x 2 2 ∧ F.g x 1 2 = 0 ∧
    F.g x 0 1 = 0 ∧ F.g x 0 2 = 0 ∧ F.g x 3 1 = 0 ∧ F.g x 3 2 = 0 := by
  obtain ⟨h1,h2,h0,h3⟩ := quarter_basis
  have he (i j : Index) :
      pairing (F.g x) (liftSpin (π/2) (basis i)) (liftSpin (π/2) (basis j)) = F.g x i j := by
    simpa only [axis_quarter x hx hy,pairing_basis] using hs (π/2) x (basis i) (basis j)
  have ha := he 1 1
  have hb := he 1 2
  have hc := he 0 1
  have hd := he 0 2
  have hf := he 3 1
  have hi := he 3 2
  simp only [h1,h2,h0,h3,pairing_neg_right,pairing_basis] at ha hb hc hd hf hi
  exact ⟨ha.symm,by linarith [hg x 1 2],by linarith,by linarith,by linarith,by linarith⟩

theorem axial_plane {F : Fields} (hg : ∀ x i j, |F.g x i j - flat i j| ≤ 1/8)
    (x : Space) (hx : 0 < radiusSq (xy x)) :
    0 < pairing (F.g x) (axial x) (axial x) ∧
    pairing (F.g x) (basis 0) (basis 0) * pairing (F.g x) (axial x) (axial x) -
      pairing (F.g x) (basis 0) (axial x) ^ 2 < 0 := by
  have hn : axial x ≠ 0 := by
    intro he
    have h1 := congrFun he 1
    have h2 := congrFun he 2
    simp [axial] at h1 h2
    simp [radiusSq,xy,h1,h2] at hx
  obtain ⟨ht,hs⟩ := small_signature hg
  have hp := hs x (axial x) rfl hn
  rw [pairing_basis]
  exact ⟨hp,sub_neg_of_lt (lt_of_lt_of_le (mul_neg_of_neg_of_pos (ht x) hp) (sq_nonneg _))⟩

def axisRay (z r : ℝ) : Space := ![r,0,z]

lemma ray_pairing (g : Tensor) (z r : ℝ) :
    pairing g (axial (axisRay z r)) (axial (axisRay z r)) = r^2 * g 2 2 := by
  simp [pairing,axial,axisRay,Index,Fin.sum_univ_succ]
  ring

/-- The squared axial length divided by r² times the radial metric coefficient
approaches one along a Cartesian ray. Axisymmetry rotates the ray freely. -/
theorem axis_flatness {F : Fields}
    (hs : ∀ θ x v w, pairing (F.g (spin θ x)) (liftSpin θ v) (liftSpin θ w) =
      pairing (F.g x) v w)
    (hg : ∀ x i j, F.g x i j = F.g x j i)
    (hp : ∀ x i j, |F.g x i j - flat i j| ≤ 1/8)
    (hc : ∀ i j, Continuous (fun x => F.g x i j)) (z : ℝ) :
    Tendsto (fun r : ℝ =>
      pairing (F.g (axisRay z r)) (axial (axisRay z r)) (axial (axisRay z r)) /
      (r^2 * F.g (axisRay z r) 1 1)) (𝓝[≠] 0) (𝓝 1) := by
  have hh : Continuous (axisRay z) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [axisRay] <;> fun_prop
  have he := (axis_isotropic hs hg (axisRay z 0) rfl rfl).1
  have hn : F.g (axisRay z 0) 1 1 ≠ 0 := by
    have h := (abs_le.mp (hp (axisRay z 0) 1 1)).1
    norm_num [flat] at h
    linarith
  have ht (i : Index) : Tendsto (fun r => F.g (axisRay z r) i i) (𝓝[≠] 0)
      (𝓝 (F.g (axisRay z 0) i i)) :=
    (((hc i i).comp hh).tendsto 0).mono_left nhdsWithin_le_nhds
  have hl := (ht 2).div (ht 1) hn
  rw [← he,div_self hn] at hl
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : r ≠ (0:ℝ) := hr
  rw [Pi.div_apply,ray_pairing,mul_div_mul_left _ _ (pow_ne_zero 2 hr')]


/-- Even a varying angle of approach gives the same axial regularity limit. -/
theorem axis_flatness_spin {F : Fields}
    (hs : ∀ θ x v w, pairing (F.g (spin θ x)) (liftSpin θ v) (liftSpin θ w) =
      pairing (F.g x) v w)
    (hg : ∀ x i j, F.g x i j = F.g x j i)
    (hp : ∀ x i j, |F.g x i j - flat i j| ≤ 1/8)
    (hc : ∀ i j, Continuous (fun x => F.g x i j)) (z : ℝ) (θ : ℝ → ℝ) :
    Tendsto (fun r : ℝ =>
      let x := spin (θ r) (axisRay z r)
      let e := liftSpin (θ r) (basis 1)
      pairing (F.g x) (axial x) (axial x) / (r^2 * pairing (F.g x) e e))
      (𝓝[≠] 0) (𝓝 1) := by
  simp only [axial_spin,hs,pairing_basis]
  exact axis_flatness hs hg hp hc z

theorem small_metric {F : Fields} {δ B : ℝ} {h : Space → Tensor}
    (he : ∀ x i j, F.g x i j = flat i j + δ^2 * h x i j)
    (hb : ∀ x i j, |h x i j| ≤ B) (hδ : δ^2 * B ≤ 1/8) :
    ∀ x i j, |F.g x i j - flat i j| ≤ 1/8 := by
  intro x i j
  rw [he,add_sub_cancel_left,abs_mul,abs_of_nonneg (sq_nonneg δ)]
  exact (mul_le_mul_of_nonneg_left (hb x i j) (sq_nonneg δ)).trans hδ

end Dust
