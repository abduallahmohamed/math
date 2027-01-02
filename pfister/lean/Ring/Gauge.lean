import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace Dust.Gauge
abbrev Space := EuclideanSpace ℝ (Fin 3)
def e (i : Fin 3) : Space := EuclideanSpace.single i 1

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def weight (C : Space → V) (x : Space) : ℝ := ‖C x‖ ^ 2 / (1 + ‖x‖ ^ 2)
def energy (D : Fin 3 → Space → V) (x : Space) : ℝ := ∑ i, ‖D i x‖ ^ 2
def flux (C : Space → V) (i : Fin 3) (x : Space) : ℝ := x i * weight C x
def diffFlux (C : Space → V) (D : Fin 3 → Space → V) (i : Fin 3) (x : Space) : ℝ :=
  weight C x + x i * ((2 * ⟪C x, D i x⟫ * (1 + ‖x‖ ^ 2) -
    ‖C x‖ ^ 2 * (2 * x i)) / (1 + ‖x‖ ^ 2)^2)

variable {C : Space → V} {D : Fin 3 → Space → V}

lemma flux_deriv (x : Space) (i : Fin 3) (h : HasLineDerivAt ℝ C (D i x) x (e i)) :
    HasLineDerivAt ℝ (flux C i) (diffFlux C D i x) x (e i) := by
  unfold HasLineDerivAt at *
  have h₁ : HasDerivAt (fun t : ℝ => (x + t • e i) i) 1 0 := by
    simpa [e] using ((hasDerivAt_id' (0 : ℝ)).const_add (x i))
  have h₂ := (((hasDerivAt_id' (0 : ℝ)).smul_const (e i)).const_add x).norm_sq.const_add 1
  have h₃ := h₁.fun_mul (h.norm_sq.fun_div h₂ (by simp; positivity))
  simpa [flux, diffFlux, weight, e, EuclideanSpace.inner_single_right] using h₃

lemma integral_partial_zero {f g : Space → ℝ} {i : Fin 3} (hf : Integrable f)
    (hg : Integrable g) (hd : ∀ x, HasLineDerivAt ℝ f (g x) x (e i)) :
    ∫ x, g x = 0 := by
  simpa using integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := volume) (f := fun _ : Space => (1 : ℝ)) (f' := fun _ => 0)
    (g := f) (g' := g) (v := e i) (B := ContinuousLinearMap.mul ℝ ℝ)
    (by simp) (by simpa) (by simpa)
    (fun _ _ => hasDerivAt_const 0 1) (fun x _ => hd x)

lemma hardy_pointwise (C : Space → V) (D : Fin 3 → Space → V) (x : Space) :
    weight C x ≤ 2 * ∑ i, diffFlux C D i x + 4 * energy D x := by
  let q := 1 + ‖x‖ ^ 2
  have hq : 0 < q := by unfold q; positivity
  have H (i : Fin 3) :
      2 * weight C x - 5 * (x i)^2 * ‖C x‖^2 / q^2 ≤
      2 * diffFlux C D i x + 4 * ‖D i x‖^2 := by
    have h := sq_nonneg ‖(x i / q) • C x + (2 : ℝ) • D i x‖
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul,
      norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs] at h
    unfold diffFlux weight
    change 2 * (‖C x‖^2 / q) - _ ≤ 2 * (‖C x‖^2 / q + x i *
      ((2 * ⟪C x, D i x⟫ * q - ‖C x‖^2 * (2 * x i)) / q^2)) + _
    field_simp at h ⊢
    linarith only [h]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => H i)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div, ← Finset.sum_mul,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hr : ∑ i, (x i)^2 = q - 1 := by simp [q, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs]
  rw [hr] at hsum
  refine le_trans ?_ hsum
  change ‖C x‖^2 / q ≤ _ * (2 * (‖C x‖^2 / q)) - _
  field_simp
  norm_num
  nlinarith [sq_nonneg ‖C x‖]

/-- Nonsingular Hardy estimate on all of three-space. Only the explicitly listed
integrability and directional differentiability requirements are needed. -/
theorem hardy (hd : ∀ i x, HasLineDerivAt ℝ C (D i x) x (e i))
    (hf : ∀ i, Integrable (flux C i)) (hdf : ∀ i, Integrable (diffFlux C D i))
    (hw : Integrable (weight C)) (he : Integrable (energy D)) :
    ∫ x, weight C x ≤ 4 * ∫ x, energy D x := by
  have hf' := integrable_finsetSum Finset.univ (fun i _ => hdf i)
  have H := integral_mono hw ((hf'.const_mul 2).add (he.const_mul 4))
    (fun x => hardy_pointwise C D x)
  simp only [Pi.add_apply] at H
  rw [integral_add (hf'.const_mul 2) (he.const_mul 4), integral_const_mul,
    integral_const_mul, integral_finsetSum _ (fun i _ => hdf i)] at H
  have hzero (i : Fin 3) : ∫ x, diffFlux C D i x = 0 :=
    integral_partial_zero (hf i) (hdf i) (fun x => flux_deriv x i (hd i x))
  simpa [hzero] using H


variable {F DF : Fin 3 → Space → V}

def transport (C : Space → V) (F : Fin 3 → Space → V) (i : Fin 3) (x : Space) :=
  ⟪C x, F i x⟫
def dTransport (C : Space → V) (D F DF : Fin 3 → Space → V) (i : Fin 3) (x : Space) :=
  ⟪D i x, F i x⟫ + ⟪C x, DF i x⟫

lemma transport_deriv (i : Fin 3) (x : Space) (hd : HasLineDerivAt ℝ C (D i x) x (e i))
    (hF : HasLineDerivAt ℝ (F i) (DF i x) x (e i)) :
    HasLineDerivAt ℝ (transport C F i) (dTransport C D F DF i x) x (e i) := by
  unfold HasLineDerivAt at *
  simpa [transport, dTransport, add_comm] using hd.inner ℝ hF

/-- Vanishing for a perturbation of the vector Laplacian in divergence form.
Here D is the coordinate derivative of C, F is the perturbed flux, DF its
diagonal derivative, and S the source in div F = S. The smallness condition
is pointwise, before any integration. No boundary term or Hardy estimate
is assumed. The Haar measure is Lebesgue volume on three-dimensional space. -/
theorem vanishes {η : ℝ} {S : Space → V}
    (hη : 0 ≤ η) (hsmall : 5 * η < 1) (hc : Continuous C)
    (hd : ∀ i x, HasLineDerivAt ℝ C (D i x) x (e i))
    (hF : ∀ i x, HasLineDerivAt ℝ (F i) (DF i x) x (e i))
    (hpde : ∀ x, ∑ i, DF i x = S x)
    (herr : ∀ x, (∑ i, ⟪D i x, D i x - F i x⟫) - ⟪C x, S x⟫ ≤
      η * (energy D x + weight C x))
    (hf : ∀ i, Integrable (flux C i)) (hdf : ∀ i, Integrable (diffFlux C D i))
    (ht : ∀ i, Integrable (transport C F i))
    (hdt : ∀ i, Integrable (dTransport C D F DF i))
    (hw : Integrable (weight C)) (he : Integrable (energy D)) : C = 0 := by
  have hh := hardy hd hf hdf hw he
  have hzero (i : Fin 3) : ∫ x, dTransport C D F DF i x = 0 :=
    integral_partial_zero (ht i) (hdt i) (fun x => transport_deriv i x (hd i x) (hF i x))
  have hbound (x : Space) :
      energy D x - ∑ i, dTransport C D F DF i x ≤ η * (energy D x + weight C x) := by
    specialize herr x
    rw [← hpde, inner_sum] at herr
    simp only [inner_sub_right, real_inner_self_eq_norm_sq, Finset.sum_sub_distrib,
      ← sub_add_eq_sub_sub] at herr
    simpa only [energy, dTransport, Finset.sum_add_distrib, sub_add_eq_sub_sub] using herr
  have hi := integrable_finsetSum Finset.univ (fun i _ => hdt i)
  have h := integral_mono (he.sub hi) ((he.add hw).const_mul η) (fun x => hbound x)
  simp only [Pi.add_apply, Pi.sub_apply] at h
  rw [integral_sub he hi, integral_finsetSum _ (fun i _ => hdt i), integral_const_mul,
    integral_add he hw] at h
  simp only [hzero, Finset.sum_const_zero, sub_zero] at h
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
  linarith only [hstrict, h, mul_le_mul_of_nonneg_left hh hη]

private lemma young (v w : V) (a : ℝ) :
    2 * a * ⟪v,w⟫ ≤ a^2 * ‖v‖^2 + ‖w‖^2 := by
  have h := sq_nonneg ‖a • v - w‖
  rw [norm_sub_sq_real, real_inner_smul_left, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs] at h
  linarith

/-- Sufficient pointwise condition using squared norms of flux error and source.
Combining this lemma with vanishes removes the sign of the lower-order terms. -/
lemma pointwise_error {η : ℝ} (hη : 0 < η) (x : Space) (s : V)
    (hb : (∑ i, ‖D i x - F i x‖^2) + (1 + ‖x‖^2) * ‖s‖^2 ≤
      η^2 * (energy D x + weight C x)) :
    (∑ i, ⟪D i x, D i x - F i x⟫) - ⟪C x, s⟫ ≤ η * (energy D x + weight C x) := by
  have hsum := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => young (D i x) (D i x - F i x) η)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hs : -(2 * η) * ⟪C x, s⟫ ≤
      η^2 * weight C x + (1 + ‖x‖^2) * ‖s‖^2 := by
    let q := 1 + ‖x‖^2
    have hq : 0 < q := by unfold q; positivity
    have h := young (C x) s (-η / q)
    change _ ≤ η^2 * (‖C x‖^2 / q) + q * ‖s‖^2
    field_simp at h ⊢
    linarith only [h]
  apply le_of_mul_le_mul_left _ (show 0 < 2 * η by positivity)
  unfold energy at *
  linarith only [hsum, hs, hb]


/-- All fields and first derivatives used below may decay as slowly as inverse
square. A separate constant is allowed for each field. -/
def Decays (u : Space → V) : Prop :=
  ∃ M : ℝ, ∀ x : Space, ‖u x‖ ≤ M / (1 + ‖x‖)^2

omit [InnerProductSpace ℝ V] in
lemma Decays.squares {u : Space → V} (h : Decays u) (hc : Continuous u) :
    Integrable (fun x => ‖u x‖^2) := by
  obtain ⟨M, hM⟩ := h
  have hi := integrable_one_add_norm (μ := (volume : Measure Space)) (r := 4)
    (by simp [Space]; norm_num)
  apply (hi.const_mul (M^2)).mono' (by fun_prop)
  refine Filter.Eventually.of_forall (fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.rpow_neg (by positivity),
    Real.rpow_ofNat]
  refine (pow_le_pow_left₀ (norm_nonneg _) (hM x) 2).trans_eq ?_
  rw [div_pow, ← pow_mul, div_eq_mul_inv]

lemma inner_integrable {u v : Space → V} (hu : Continuous u) (hv : Continuous v)
    (du : Decays u) (dv : Decays v) : Integrable (fun x => ⟪u x, v x⟫) := by
  apply ((du.squares hu).add (dv.squares hv)).mono' (by fun_prop)
  refine Filter.Eventually.of_forall (fun x => ?_)
  rw [Real.norm_eq_abs, Pi.add_apply]
  exact (abs_real_inner_le_norm _ _).trans (by nlinarith [sq_nonneg (‖u x‖ - ‖v x‖)])

def multiplier (i : Fin 3) (x : Space) : ℝ := x i / (1 + ‖x‖^2)
lemma multiplier_bound (i : Fin 3) (x : Space) : ‖multiplier i x‖ ≤ 1 := by
  unfold multiplier
  rw [norm_div, Real.norm_eq_abs (1 + _), abs_of_pos (by positivity),
    div_le_iff₀ (by positivity), one_mul]
  exact (PiLp.norm_apply_le x i).trans (by nlinarith [sq_nonneg (‖x‖ - 1)])

lemma mul_integrable {u : Space → ℝ} (hu : Integrable u) (i : Fin 3) :
    Integrable (fun x => multiplier i x * u x) :=
  hu.bdd_mul (by apply Continuous.aestronglyMeasurable; unfold multiplier; fun_prop (disch := (intros; positivity)))
    (Filter.Eventually.of_forall (multiplier_bound i))

/-- Gauge vanishing from a three-dimensional stationary divergence-form equation
and pointwise estimates. No integral assumptions. The target may in particular
be the Euclidean space of the four Cartesian components of the gauge vector. -/
theorem vanishes_of_decay {η : ℝ} {S : Space → V} (hη : 0 < η) (hsmall : 5 * η < 1)
    (hc : Continuous C) (hdc : ∀ i, Continuous (D i))
    (hfc : ∀ i, Continuous (F i)) (hdfc : ∀ i, Continuous (DF i))
    (dc : Decays C) (dd : ∀ i, Decays (D i))
    (df : ∀ i, Decays (F i)) (ddf : ∀ i, Decays (DF i))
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
  apply vanishes hη.le hsmall hc hd hF hpde
    (fun x => pointwise_error hη x (S x) (hbound x)) hf hdf _ _ hw
  · exact integrable_finsetSum Finset.univ (fun i _ => (dd i).squares (hdc i))
  · exact fun i => inner_integrable hc (hfc i) dc (df i)
  · exact fun i => (inner_integrable (hdc i) (hfc i) (dd i) (df i)).add
      (inner_integrable hc (hdfc i) dc (ddf i))

omit [InnerProductSpace ℝ V] in
private lemma three_sq (v : Fin 3 → V) : ‖∑ i, v i‖^2 ≤ 3 * ∑ i, ‖v i‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  nlinarith [sq_nonneg (‖v 0‖ - ‖v 1‖), sq_nonneg (‖v 0‖ - ‖v 2‖),
    sq_nonneg (‖v 1‖ - ‖v 2‖)]

omit [InnerProductSpace ℝ V] in
private lemma pair_sq (v w : V) : ‖v + w‖^2 ≤ 2 * ‖v‖^2 + 2 * ‖w‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le v w) 2).trans ?_
  nlinarith [sq_nonneg (‖v‖ - ‖w‖)]

/-- Sufficient coefficient bounds for the small perturbation estimate.
A is the deviation of the spatial principal matrix from the identity,
B and Z are the first- and zeroth-order terms after conversion to divergence
form. The estimates need only hold at the point x. -/
lemma coefficient_estimate (x : Space) (s : V) (b : ℝ) (A : Fin 3 → Fin 3 → ℝ)
    (B : Fin 3 → V →L[ℝ] V) (Z : V →L[ℝ] V)
    (hA : ∀ i j, (A i j)^2 ≤ b^2)
    (hB : ∀ j, (1 + ‖x‖^2) * ‖B j‖^2 ≤ b^2)
    (hZ : (1 + ‖x‖^2)^2 * ‖Z‖^2 ≤ b^2)
    (hf : ∀ i, F i x = D i x + ∑ j, A i j • D j x)
    (hs : s = (∑ j, B j (D j x)) + Z (C x)) :
    (∑ i, ‖D i x - F i x‖^2) + (1 + ‖x‖^2) * ‖s‖^2 ≤
      (4 * b)^2 * (energy D x + weight C x) := by
  let q := 1 + ‖x‖^2
  have hq : 0 < q := by unfold q; positivity
  have h₁ (i : Fin 3) : ‖D i x - F i x‖^2 ≤ 3 * (b^2 * energy D x) := by
    rw [hf, sub_add_cancel_left, norm_neg]
    refine (three_sq (fun j => A i j • D j x)).trans ?_
    unfold energy
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_right (hA i j) (sq_nonneg _)
  have ha := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h₁ i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at ha
  norm_num at ha
  have h₂ : q * ‖∑ j, B j (D j x)‖^2 ≤ 3 * (b^2 * energy D x) := by
    refine (mul_le_mul_of_nonneg_left (three_sq (fun j => B j (D j x))) hq.le).trans ?_
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold energy
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    refine (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) ((B j).le_opNorm (D j x)) 2) hq.le).trans ?_
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hB j) (sq_nonneg _)
  have h₃ : q * ‖Z (C x)‖^2 ≤ b^2 * weight C x := by
    refine (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (Z.le_opNorm (C x)) 2) hq.le).trans ?_
    change _ ≤ b^2 * (‖C x‖^2 / q)
    change q^2 * ‖Z‖^2 ≤ b^2 at hZ
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hZ (sq_nonneg ‖C x‖)]
  have h₄ := mul_le_mul_of_nonneg_left (pair_sq (∑ j, B j (D j x)) (Z (C x))) hq.le
  have hE : 0 ≤ energy D x := by unfold energy; positivity
  have hW : 0 ≤ weight C x := by unfold weight; positivity
  rw [hs]
  change _ + q * _ ≤ _
  linarith only [ha, h₂, h₃, h₄, mul_nonneg (sq_nonneg b) hE, mul_nonneg (sq_nonneg b) hW]


lemma flux_decay {b : ℝ} {A : Space → Fin 3 → Fin 3 → ℝ}
    (hb : 0 ≤ b) (hA : ∀ x i j, (A x i j)^2 ≤ b^2)
    (hf : ∀ i x, F i x = D i x + ∑ j, A x i j • D j x)
    (dd : ∀ i, Decays (D i)) (i : Fin 3) : Decays (F i) := by
  unfold Decays at dd
  choose M hM using dd
  refine ⟨M i + ∑ j, b * M j, fun x => ?_⟩
  rw [hf, add_div, Finset.sum_div]
  refine (norm_add_le _ _).trans (add_le_add (hM i x) ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul, Real.norm_eq_abs, mul_div_assoc]
  have h : |A x i j| ≤ b := by nlinarith [sq_abs (A x i j), hA x i j]
  exact mul_le_mul h (hM j x) (norm_nonneg _) hb

/-- Gauge vanishing for a system with small coefficients, in the spatial
Cartesian coordinates of the manuscript. The principal matrix is I + A.
The first-order coefficients B and the zeroth-order term Z act on the whole
component space. Differentiating the principal coefficients when passing
to divergence form is accounted for in B.

The geometric inputs still required are the divergence-form PDE from Bianchi,
its coefficient bounds, and the regularity and decay of C, D and DF. -/
theorem gauge_zero {b : ℝ} {A : Space → Fin 3 → Fin 3 → ℝ}
    {B : Space → Fin 3 → V →L[ℝ] V} {Z : Space → V →L[ℝ] V}
    (hb : 0 < b) (hsmall : 20 * b < 1)
    (hA : ∀ x i j, (A x i j)^2 ≤ b^2)
    (hB : ∀ x j, (1 + ‖x‖^2) * ‖B x j‖^2 ≤ b^2)
    (hZ : ∀ x, (1 + ‖x‖^2)^2 * ‖Z x‖^2 ≤ b^2)
    (hc : Continuous C) (hdc : ∀ i, Continuous (D i))
    (hfc : ∀ i, Continuous (F i)) (hdfc : ∀ i, Continuous (DF i))
    (dc : Decays C) (dd : ∀ i, Decays (D i)) (ddf : ∀ i, Decays (DF i))
    (hd : ∀ i x, HasLineDerivAt ℝ C (D i x) x (e i))
    (hf : ∀ i x, F i x = D i x + ∑ j, A x i j • D j x)
    (hF : ∀ i x, HasLineDerivAt ℝ (F i) (DF i x) x (e i))
    (hpde : ∀ x, ∑ i, DF i x = (∑ j, B x j (D j x)) + Z x (C x)) : C = 0 := by
  apply vanishes_of_decay (η := 4 * b) (by positivity) (by linarith only [hsmall])
    hc hdc hfc hdfc dc dd (flux_decay hb.le hA hf dd) ddf hd hF hpde
  exact fun x => coefficient_estimate x _ b (A x) (B x) (Z x)
    (hA x) (hB x) (hZ x) (fun i => hf i x) rfl

#print axioms hardy
#print axioms gauge_zero
end Dust.Gauge
