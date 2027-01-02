import Ring.ProjectedMotion
import Ring.WaveConstant

noncomputable section
open Dust.Finite Dust.Clock Set MeasureTheory
namespace Dust.Spectral
variable {a : ℝ} {n : ℕ}
set_option maxHeartbeats 900000

theorem motion_kernel (ha : 1 < a-1) (hn : a ≤ 2*n)
    (V : DiskVector (show 1 < a by linarith)) :
    let h : 1 < a := by linarith
    SymLap h V → SmoothLaps h V → LinearMotion ha hn V →
    ∃ c : ℝ, ∀ x ∈ closedRegion 2, vectorValue h V x = (c,0) := by
  intro h hs hc he
  let c := amplitude h (waveDisk h 0 V) 2
  have ht : ∀ x ∈ closedRegion 2, vectorValue h (waveDisk h 0 V) x = (c,0) := by
    simpa only [Nat.cast_one,sub_self] using (projected_pair ha hn V 1 le_rfl hs hc he).2.2
  have hv : Continuous (vectorValue h V) := (shape_c1 (lift_shape ha (V,diskDensity ha))).continuous
  have hh (r : ℝ) (hr : r ∈ Ioc (0:ℝ) 2) (θ : ℝ) : rawLap h V r θ = (c:ℂ) := by
    have hd : Continuous (rawLap h V r) := by
      unfold rawLap turnXY
      apply asC_continuous.comp
      apply hv.comp
      fun_prop
    have hz (k : ℤ) (hk : k ≠ 0) : waveAvg k (rawLap h V r) = 0 := by
      rw [wave_axis hs k hr,projected_zero ha hn V hs hc he k hk]
      simp [amplitude,vectorValue,diskValue]
    rw [wave_constant hd (raw_periodic h V r) hz θ,wave_axis hs 0 hr]
    unfold amplitude
    rw [ht _ (axis_mem hr)]
  have hf (r : ℝ) (hr : r ∈ Ioc (0:ℝ) 2) : amplitude h V r = c := by
    have hb := congrArg Complex.re (hh r hr 0)
    simpa [rawLap,turnXY,asC,amplitude] using hb
  have hp : PureMode h V 0 := by
    intro r hr θ
    rw [hf r hr,zpow_zero,mul_one]
    simpa [rawLap,turnXY] using hh r hr θ
  exact ⟨c,mode_constant ha V hp hf (Or.inr rfl)⟩

def centerShift (h : 1 < a) (V : DiskVector h) :=
  ∫ x in {x : XY | x.1^2+x.2^2 < 4}, density x * (vectorValue h V x).1

lemma center_translation {h : 1 < a} {V : DiskVector h} {c : ℝ}
    (he : ∀ x ∈ closedRegion 2, vectorValue h V x = (c,0)) :
    centerShift h V = c := by
  have hs : MeasurableSet {x : XY | x.1^2+x.2^2 < 4} :=
    (isOpen_lt (by fun_prop) continuous_const).measurableSet
  have ht : Function.support density ⊆ {x : XY | x.1^2+x.2^2 < 4} := by
    intro x hx
    have hu : x.1^2+x.2^2 ≤ (3/2:ℝ)^2 := density_support hx
    change x.1^2+x.2^2 < 4
    linarith
  unfold centerShift
  calc
    _ = ∫ x in {x : XY | x.1^2+x.2^2 < 4}, density x * c := by
      apply setIntegral_congr_fun hs
      intro x hx
      have hu : x ∈ closedRegion 2 := by
        change x.1^2+x.2^2 < 4 at hx
        change x.1^2+x.2^2 ≤ (2:ℝ)^2
        linarith
      simp only [he x hu]
    _ = c := by
      rw [integral_mul_const,← integral_indicator hs,indicator_eq_self.mpr ht,density_mass,one_mul]

theorem centered_kernel (ha : 1 < a-1) (hn : a ≤ 2*n)
    (V : DiskVector (show 1 < a by linarith)) :
    let h : 1 < a := by linarith
    SymLap h V → SmoothLaps h V → LinearMotion ha hn V → centerShift h V = 0 → V = 0 := by
  intro h hs hc he hz
  obtain ⟨c,ht⟩ := motion_kernel ha hn V hs hc he
  rw [center_translation ht] at hz
  subst c
  exact disk_zero ht

end Dust.Spectral
