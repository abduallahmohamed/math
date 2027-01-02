import Ring.HalfLimit
import Ring.HalfIntegral
noncomputable section
open MeasureTheory Filter Topology Set
namespace Dust.Spectral
set_option maxHeartbeats 800000
variable {n : ℕ} {K b : Space → ℝ} {C : ℝ}

def rawPotential (b : Space → ℝ) (x : Space) := ∫ y, gravKernel (x-y) * b y

theorem rawPotential_line (hc : 0 ≤ C) (mb : Continuous b) (hb : ∀ y, |b y| ≤ C * massWeight y)
    (x : Space) (k : Fin 3) :
    HasLineDerivAt ℝ (rawPotential b) (-(∫ y, fluxKernel k (x-y) * b y)) x (axisStep k) := by
  have hi := newton_finite (K:=gravKernel) (by decide : 1 ≤ 2) hc
    radial_cont.measurable.inv mb.measurable grav_bound hb
  have hu : Tendsto (fun t : ℝ => t • axisStep k) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
    have h : Continuous (fun t : ℝ => t • axisStep k) := by fun_prop
    simpa using (h.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s:={0}ᶜ))
  have hs : Tendsto (fun t : ℝ => -t) (𝓝[≠] (0:ℝ)) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (continuous_neg.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using ht
  obtain ⟨hf,ht⟩ := half_limit hc mb hb k x (u:=fun _ => 0) tendsto_const_nhds
    (s:=fun t => t) tendsto_id
  simp only [add_zero] at hf ht
  obtain ⟨hg,hr⟩ := half_limit hc mb hb k x hu hs
  have he : (∫ z, -fluxKernel k z / 2 * b (x-z)) =
      (-1/2 : ℝ) * (∫ y, fluxKernel k (x-y) * b y) := by
    rw [← integral_sub_left_eq_self (fun y => fluxKernel k (x-y) * b y) volume x,
      ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    rw [sub_sub_cancel]; ring
  have hl := ht.add hr
  rw [he,show ∀ a : ℝ, -1 / 2 * a + -1 / 2 * a = -a from fun a => by ring] at hl
  unfold HasLineDerivAt
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply hl.congr'
  filter_upwards [hf,hg] with t hf' hg'
  simp only [slope_def_field,sub_zero,zero_smul,add_zero,rawPotential]
  exact (half_integral x (axisStep k) t hi hf' hg').symm

end Dust.Spectral
