import Ring.Finite
/-! Direct sign of horizontal self-force by pairing the two orders
of each particle pair. No elliptic-integral expansion is needed. -/
noncomputable section
namespace Dust.Spin
open MeasureTheory Set Real Dust.Finite

private theorem mean_pos {A : Type*} [MeasurableSpace A] {μ : Measure A}
    (hm : μ ≠ 0) {f : A → ℝ} (hi : Integrable f μ)
    (hp : ∀ᵐ x ∂μ, 0 < f x) : 0 < ∫ x, f x ∂μ := by
  rw [integral_pos_iff_support_of_nonneg_ae (hp.mono fun _ h => h.le) hi]
  have e : Function.support f =ᵐ[μ] univ := by
    filter_upwards [hp] with x h
    simp [Function.mem_support, h.ne']
  rw [measure_congr e]
  exact Measure.measure_univ_pos.mpr hm


lemma regular {ε S x z : ℝ} (he : 0 < ε) (hs : 0 < S) (hr : 0 < S+ε*x)
    (hd : 0 < x^2 + z^2) :
    IntegrableOn (component ε S 1 0 x z) (Ioc (0:ℝ) 1) := by
  have hp : ∀ t, 0 < sep ε S x z t := by
    intro t
    unfold sep chord
    positivity
  have hc : Continuous (component ε S 1 0 x z) := by
    unfold component
    apply Continuous.div (f := fun t => π * ε * (1 * (ε*x + 2*S*chord t) + 0 * (ε*z))) (g := fun t => sep ε S x z t * √(sep ε S x z t))
    · unfold chord; fun_prop
    · unfold sep chord; fun_prop
    · intro t; exact (mul_pos (hp t) (sqrt_pos.mpr (hp t))).ne'
  exact (hc.continuousOn.integrableOn_compact (isCompact_Icc (a := (0:ℝ)) (b := 1))).mono_set
    Ioc_subset_Icc_self

theorem pair_pos {ε S x z : ℝ} (he : 0 < ε) (hs : 0 < S) (hr : 0 < S+ε*x)
    (hd : 0 < x^2 + z^2) :
    0 < force ε S 1 0 x z + force ε (S+ε*x) 1 0 (-x) (-z) := by
  have h := regular he hs hr hd
  have k := regular (x := -x) (z := -z) he hr (by linarith) (by simpa using hd)
  unfold force
  rw [← integral_add h k]
  apply mean_pos _ (h.add k)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hc : 0 < chord t := lt_of_lt_of_le (pow_pos ht.1 2)
      (pow_le_pow_left₀ ht.1.le (le_sin_mul ht.1.le ht.2) 2)
    have hp : 0 < sep ε S x z t := by unfold sep; positivity
    have eq : sep ε (S+ε*x) (-x) (-z) t = sep ε S x z t := by unfold sep; ring
    rw [Pi.add_apply]
    unfold component
    rw [eq, ← add_div]
    apply div_pos _ (by positivity)
    convert mul_pos (mul_pos (mul_pos pi_pos he) (add_pos hs hr)) (mul_pos two_pos hc) using 1
    ring
  · apply Measure.measure_univ_pos.mp
    simp [Measure.restrict_apply, Real.volume_Ioc]

variable {A : Type*} [MeasurableSpace A]

def radialForce (ε : ℝ) (X Z : A → ℝ) (p : A × A) :=
  force ε (1+ε*X p.2) 1 0 (X p.1-X p.2) (Z p.1-Z p.2)

theorem mean_force_pos {μ : Measure A} [IsProbabilityMeasure μ]
    {ε : ℝ} {X Z : A → ℝ} (he : 0 < ε) (hr : ∀ a, 0 < 1+ε*X a)
    (hd : ∀ᵐ p ∂μ.prod μ, 0 < (X p.1-X p.2)^2 + (Z p.1-Z p.2)^2)
    (hi : Integrable (radialForce ε X Z) (μ.prod μ)) :
    0 < ∫ p, radialForce ε X Z p ∂μ.prod μ := by
  have ht := Measure.measurePreserving_swap (μ := μ) (ν := μ)
  have hs := mean_pos (by exact NeZero.ne _) (hi.add hi.swap) (by
    filter_upwards [hd] with p hp
    have e : 1+ε*X p.2 + ε*(X p.1-X p.2) = 1+ε*X p.1 := by ring
    have pos := pair_pos he (hr p.2) (e.symm ▸ hr p.1) hp
    rw [e, neg_sub, neg_sub] at pos
    exact pos)
  have hs2 : 0 < (∫ p, radialForce ε X Z p ∂μ.prod μ) + (∫ p, radialForce ε X Z p.swap ∂μ.prod μ) :=
    lt_of_lt_of_eq (show 0 < ∫ p, radialForce ε X Z p + (radialForce ε X Z ∘ Prod.swap) p ∂μ.prod μ from hs) (integral_add hi hi.swap)
  have hswap : (∫ p, radialForce ε X Z p.swap ∂μ.prod μ) = ∫ p, radialForce ε X Z p ∂μ.prod μ :=
    ht.integral_comp MeasurableEquiv.prodComm.measurableEmbedding (radialForce ε X Z)
  rw [hswap] at hs2
  linarith

theorem spin_positive {μ : Measure A} [IsProbabilityMeasure μ]
    {ε t : ℝ} {X Z acc : A → ℝ} (he : 0 < ε) (hr : ∀ a, 0 < 1+ε*X a)
    (hd : ∀ᵐ p ∂μ.prod μ, 0 < (X p.1-X p.2)^2 + (Z p.1-Z p.2)^2)
    (hi : Integrable (radialForce ε X Z) (μ.prod μ))
    (ha : Integrable acc μ) (hzero : ∫ a, acc a ∂μ = 0)
    (eq : ∀ᵐ a ∂μ, acc a + (∫ b, radialForce ε X Z (a,b) ∂μ) =
      t * ((1+ε*X a)^3)⁻¹) : 0 < t := by
  have pos := mean_force_pos he hr hd hi
  rw [integral_prod _ hi] at pos
  have e := integral_congr_ae eq
  rw [integral_add ha hi.integral_prod_left, hzero, zero_add, integral_const_mul] at e
  rw [e] at pos
  exact pos_of_mul_pos_left pos (integral_nonneg (fun a => inv_nonneg.mpr (pow_nonneg (hr a).le _)))
end Dust.Spin
#print axioms Dust.Spin.spin_positive
