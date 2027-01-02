import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The infinite high-frequency block in square-summable angular coefficients.
The fiber E i can itself be an infinite-dimensional Sobolev mode. -/

noncomputable section
namespace Dust.Tail
variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℝ (E i)]
variable {w : ι → ℝ} {N : ℝ}

private theorem estimate (hp : 0 < N) (hw : ∀ i, N ≤ (w i)^2)
    (x : lp E 2) (i : ι) :
    ‖(-(w i ^ 2)⁻¹) • x i‖ ≤ ‖(N⁻¹ • x) i‖ := by
  change _ ≤ ‖N⁻¹ • x i‖
  rw [norm_smul, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hp (hw i) |>.trans_eq
    (one_div N) |>.trans' (one_div (w i ^ 2)).symm.le) (norm_nonneg _)

def green (E : ι → Type*) [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (hp : 0 < N) (hw : ∀ i, N ≤ (w i)^2) : lp E 2 →L[ℝ] lp E 2 :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun i => (-(w i ^ 2)⁻¹) • x i,
        (lp.memℓp (N⁻¹ • x)).mono' (estimate hp hw x)⟩
      map_add' := by
        intro x y
        apply lp.ext
        funext i
        exact smul_add (-(w i ^ 2)⁻¹) (x i) (y i)
      map_smul' := by
        intro c x
        apply lp.ext
        funext i
        exact smul_comm (-(w i ^ 2)⁻¹) c (x i) }
    N⁻¹ (fun x => by
      have h : ‖N⁻¹ • x‖ = N⁻¹ * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      rw [← h]
      exact lp.norm_mono (by norm_num) (estimate hp hw x))

theorem green_norm (hp : 0 < N) (hw : ∀ i, N ≤ (w i)^2) :
    ‖green E hp hw‖ ≤ N⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [← Real.norm_of_nonneg (show 0 ≤ N⁻¹ by positivity), ← norm_smul]
  exact lp.norm_mono (by norm_num) (estimate hp hw x)

def graph (E : ι → Type*) [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (w : ι → ℝ) : Submodule ℝ (lp E 2 × lp E 2) where
  carrier := {p | ∀ i, p.2 i = (-(w i ^ 2)) • p.1 i}
  zero_mem' := by intro i; exact (smul_zero _).symm
  add_mem' := by
    intro x y hx hy i
    change x.2 i + y.2 i = _ • (x.1 i + y.1 i)
    rw [hx i, hy i, smul_add]
  smul_mem' := by
    intro c x hx i
    change c • x.2 i = _ • (c • x.1 i)
    rw [hx i, smul_comm]

def graphEquiv (hp : 0 < N) (hw : ∀ i, N ≤ (w i)^2) :
    lp E 2 ≃L[ℝ] graph E w := by
  let G := green E hp hw
  let A := G.prod (ContinuousLinearMap.id ℝ (lp E 2))
  have hA : ∀ y, A y ∈ graph E w := by
    intro y i
    change y i = -(w i ^ 2) • (-(w i ^ 2)⁻¹ • y i)
    rw [smul_smul, neg_mul_neg, mul_inv_cancel₀ (hp.trans_le (hw i)).ne', one_smul]
  let H := A.codRestrict (graph E w) hA
  let I := (ContinuousLinearMap.snd ℝ (lp E 2) (lp E 2)).comp (graph E w).subtypeL
  refine ContinuousLinearEquiv.ofContinuousLinearMap H I ?_ rfl
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  refine Prod.ext ?_ rfl
  apply lp.ext
  funext i
  change -(w i ^ 2)⁻¹ • x.val.2 i = x.val.1 i
  rw [x.property i, smul_smul, neg_mul_neg, inv_mul_cancel₀ (hp.trans_le (hw i)).ne',
    one_smul]

variable [∀ i, CompleteSpace (E i)]

/-- On the tail the unbounded operator D²+B is invertible with the graph
norm. Its perturbation B can mix all the tail modes. -/
theorem tail_inverse (B : lp E 2 →L[ℝ] lp E 2)
    (hB : ‖B‖ < N) (hw : ∀ i, N ≤ (w i)^2) :
    ∃ L : graph E w ≃L[ℝ] lp E 2, ∀ x, L x = x.val.2 + B x.val.1 := by
  have hp := lt_of_le_of_lt (norm_nonneg _) hB
  let G := green E hp hw
  let J := graphEquiv (E := E) hp hw
  let P := -(B.comp G)
  have hP : ‖P‖ < 1 := by
    rw [show P = -(B.comp G) from rfl, norm_neg]
    refine lt_of_le_of_lt (B.opNorm_comp_le G) ?_
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (green_norm hp hw) (norm_nonneg B)) ?_
    rwa [← div_eq_mul_inv, div_lt_one hp]
  have hu : IsUnit (1 - P) := (Units.oneSub P hP).isUnit
  obtain ⟨hi,hs⟩ := ContinuousLinearMap.isUnit_iff_bijective.mp hu
  let H := ContinuousLinearEquiv.ofBijective (1-P)
    (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr hs)
  refine ⟨J.symm.trans H, ?_⟩
  intro x
  have e : G x.val.2 = x.val.1 := congrArg
    (fun y : graph E w => y.val.1) (J.apply_symm_apply x)
  change x.val.2 - -B (G x.val.2) = _
  rw [sub_neg_eq_add, e]

omit [∀ i, CompleteSpace (E i)] in
/-- The two components of the graph norm have explicit, uniform estimates. -/
theorem bounds (B : lp E 2 →L[ℝ] lp E 2)
    (hB : ‖B‖ < N) (hw : ∀ i, N ≤ (w i)^2)
    (x : graph E w) (y : lp E 2) (eq : x.val.2 + B x.val.1 = y) :
    ‖x.val.1‖ ≤ ‖y‖ / (N - ‖B‖) ∧ ‖x.val.2‖ ≤ N * ‖y‖ / (N - ‖B‖) := by
  have hp := lt_of_le_of_lt (norm_nonneg _) hB
  let J := graphEquiv (E := E) hp hw
  have e : green E hp hw x.val.2 = x.val.1 := congrArg
    (fun z : graph E w => z.val.1) (J.apply_symm_apply x)
  have hg := (green E hp hw).le_of_opNorm_le (green_norm hp hw) x.val.2
  rw [e, ← div_eq_inv_mul, le_div_iff₀ hp] at hg
  have he : ‖x.val.2‖ ≤ ‖y‖ + ‖B‖ * ‖x.val.1‖ := by
    have hx : x.val.2 = y - B x.val.1 := eq_sub_iff_add_eq.mpr eq
    rw [hx]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (B.le_opNorm _))
  constructor
  · rw [le_div_iff₀ (sub_pos.mpr hB)]
    linarith only [hg, he]
  · rw [le_div_iff₀ (sub_pos.mpr hB)]
    linarith only [mul_le_mul_of_nonneg_left he hp.le,
      mul_le_mul_of_nonneg_left hg (norm_nonneg B)]

/-- Cut off complete pairs (j,2-j) about 1, not individual unsigned frequencies. -/
def High (K : ℕ) := {j : ℤ // (K : ℤ) < |j - 1|}

theorem partner (K : ℕ) (j : High K) : (K : ℤ) < |(2 - j.val) - 1| := by
  rw [show (2 - j.val) - 1 = -(j.val - 1) by ring, abs_neg]
  exact j.property

theorem cutoff (K : ℕ) (j : High K) : (K : ℝ)^2 ≤ (j.val : ℝ)^2 := by
  have h := j.property
  have h' : (K : ℤ) ≤ |j.val| := by
    have a := abs_sub j.val 1
    rw [abs_one] at a
    omega
  have hz : (K : ℝ) ≤ |(j.val : ℝ)| := by exact_mod_cast h'
  simpa using pow_le_pow_left₀ (by positivity) hz 2

theorem paired_inverse {K : ℕ} {F : High K → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    [∀ i, CompleteSpace (F i)]
    (B : lp F 2 →L[ℝ] lp F 2) (hB : ‖B‖ < (K : ℝ)^2) :
    ∃ L : graph F (fun j => (j.val : ℝ)) ≃L[ℝ] lp F 2,
      ∀ x, L x = x.val.2 + B x.val.1 :=
  tail_inverse B hB (cutoff K)

end Dust.Tail
#print axioms Dust.Tail.tail_inverse
#print axioms Dust.Tail.bounds
#print axioms Dust.Tail.paired_inverse
