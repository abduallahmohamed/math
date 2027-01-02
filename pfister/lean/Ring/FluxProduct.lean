import Ring.HalfSlope
import Ring.NewtonUniform
noncomputable section
open MeasureTheory Filter Topology Set
namespace Dust.Spectral
set_option maxHeartbeats 300000
variable {n : ℕ} {K b : Space → ℝ} {C : ℝ}

open scoped ContDiff
variable {φ u : Space → ℝ}

lemma test_partial_cont (hd : ContDiff ℝ ∞ φ) (k : Fin 3) :
    Continuous (partialD k.succ φ) :=
  (hd.continuous_fderiv (by simp)).clm_apply continuous_const

lemma test_partial_compact (hc : HasCompactSupport φ) (k : Fin 3) :
    HasCompactSupport (partialD k.succ φ) :=
  hc.fderiv_apply ℝ _

lemma flux_absolute (hc : 0 ≤ C) (mb : Continuous b) (hb : ∀ y, |b y| ≤ C * massWeight y)
    (k : Fin 3) (x : Space) :
    (∫ y, |fluxKernel k (x-y) * b y|) ≤ C * kernelConstant 2 := by
  have ht := weighted_potential (n:=2) le_rfl hc (K:=fun z => |fluxKernel k z|) (b:=fun z => |b z|)
    (continuous_abs.measurable.comp (flux_measurable k)) mb.abs.measurable
    (fun z => by rw [abs_abs]; exact newton_flux_bound k z)
    (fun y => by rw [abs_abs]; exact hb y) x
  simp only [abs_mul]
  have hx := radius_nn x
  apply le_trans (le_abs_self _)
  apply le_trans _ ht
  exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (by linarith))

def fluxPair (b φ : Space → ℝ) (k : Fin 3) (p : Space × Space) :=
  (fluxKernel k (p.1-p.2) * b p.2) * partialD k.succ φ p.1

theorem flux_product_c1 (hc : 0 ≤ C) (mb : Continuous b) (hb : ∀ y, |b y| ≤ C * massWeight y)
    (hd : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) (k : Fin 3) :
    Integrable (fluxPair b φ k) (volume.prod volume) := by
  have hφ : Continuous (partialD k.succ φ) :=
    (hd.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hm : StronglyMeasurable (fluxPair b φ k) := by
    unfold fluxPair
    exact ((((flux_measurable k).comp (measurable_fst.sub measurable_snd)).mul
      (mb.measurable.comp measurable_snd)).mul (hφ.measurable.comp measurable_fst)).stronglyMeasurable
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · exact Eventually.of_forall fun x => (newton_finite (n:=2) le_rfl hc (flux_measurable k)
      mb.measurable (newton_flux_bound k) hb x).mul_const (partialD k.succ φ x)
  have hi : Integrable (partialD k.succ φ) := hφ.integrable_of_hasCompactSupport (test_partial_compact hs k)
  refine (hi.abs.const_mul (C * kernelConstant 2)).mono'
    hm.norm.integral_prod_right'.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simp only [fluxPair,Real.norm_eq_abs,abs_mul,integral_mul_const]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  simpa only [abs_mul] using flux_absolute hc mb hb k x

theorem flux_product (hc : 0 ≤ C) (mb : Continuous b) (hb : ∀ y, |b y| ≤ C * massWeight y)
    (hd : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (k : Fin 3) :
    Integrable (fluxPair b φ k) (volume.prod volume) :=
  flux_product_c1 hc mb hb (hd.of_le (by simp)) hs k

end Dust.Spectral
