import Ring.NewtonJoin
import Ring.NewtonFar
import Ring.NewtonFinite
import Ring.RadialRatio
noncomputable section
open MeasureTheory Filter Topology Set
namespace Dust.Spectral
set_option maxHeartbeats 800000
variable {n : ℕ} {K b : Space → ℝ} {C : ℝ}

theorem newton_asymptotic {A : Space → ℝ}
    (hn : n ≤ 2) (hc : 0 ≤ C) (mk : Measurable K) (mb : Measurable b)
    (hk : ∀ z, |K z| ≤ (radial z)⁻¹ ^ n) (hb : ∀ y, |b y| ≤ C * massWeight y)
    (ha : ∀ x, |A x| ≤ 1) (hl : ∀ y, Tendsto (fun x => radial x ^ n * K (x-y) - A x)
      (comap radial atTop) (𝓝 0)) :
    Tendsto (fun x => radial x ^ n * (∫ y, K (x-y) * b y) - A x * (∫ y, b y))
      (comap radial atTop) (𝓝 0) := by
  have ib : Integrable b := by
    refine (radial_decay.const_mul C).mono' mb.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs]; exact hb y
  have ht := (nearPart_limit hn hc mk mb hk hb).add (farPart_limit mk mb ib hk ha hl)
  rw [zero_add] at ht
  apply ht.congr'
  filter_upwards with x
  rw [split_integral mk mb x (newton_finite hn hc mk mb hk hb x)]
  ring

def gravKernel (z : Space) := (radial z)⁻¹
def fluxKernel (k : Fin 3) (z : Space) := z k / radial z ^ 3

lemma newton_flux_bound (k : Fin 3) (z : Space) : |fluxKernel k z| ≤ (radial z)⁻¹ ^ 2 := by
  rcases (radius_nn z).eq_or_lt with h|h
  · simp [fluxKernel,← h]
  rw [fluxKernel,abs_div,abs_of_pos (pow_pos h 3)]
  apply le_trans (div_le_div_of_nonneg_right (coord_le_radial z k) (by positivity))
  exact le_of_eq (by field_simp)

lemma grav_bound (z : Space) : |gravKernel z| ≤ (radial z)⁻¹ ^ 1 := by
  have := radius_nn z
  rw [gravKernel,abs_of_nonneg (by positivity),pow_one]

lemma flux_measurable (k : Fin 3) : Measurable (fluxKernel k) :=
  (measurable_pi_apply k).div (radial_cont.measurable.pow_const (3:ℕ))

theorem grav_limit (hc : 0 ≤ C) (mb : Measurable b) (hb : ∀ y, |b y| ≤ C * massWeight y) :
    Tendsto (fun x => radial x * (∫ y, gravKernel (x-y) * b y))
      (comap radial atTop) (𝓝 (∫ y, b y)) := by
  have ht := newton_asymptotic (K:=gravKernel) (A:=fun _ => 1) (by decide : 1 ≤ 2) hc
    radial_cont.measurable.inv mb grav_bound hb (by simp) (fun y => by
      simpa only [pow_one,gravKernel,← div_eq_mul_inv,sub_self] using (radial_ratio y).sub_const 1)
  simp only [pow_one,one_mul] at ht
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa using ht.norm)

theorem newton_flux_limit (hc : 0 ≤ C) (mb : Measurable b) (hb : ∀ y, |b y| ≤ C * massWeight y)
    (k : Fin 3) :
    Tendsto (fun x => radial x ^ 2 * (∫ y, fluxKernel k (x-y) * b y)
      - x k / radial x * (∫ y, b y)) (comap radial atTop) (𝓝 0) := by
  refine newton_asymptotic le_rfl hc (flux_measurable k) mb (newton_flux_bound k) hb ?_
    (fun y => direction_diff y k)
  intro x
  rcases (radius_nn x).eq_or_lt with h|h
  · simp [← h]
  rw [abs_div,abs_of_pos h,div_le_iff₀ h,one_mul]
  exact coord_le_radial x k

end Dust.Spectral
