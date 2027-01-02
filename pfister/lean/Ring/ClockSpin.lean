import Ring.RadialClock
import Ring.ClockExample
import Ring.ClockMass
import Ring.SmoothClock
import Ring.ScaledTube

open Dust.Finite Dust.Spin Real Filter Topology Set MeasureTheory
open scoped ContDiff
noncomputable section
namespace Dust.Clock
set_option maxHeartbeats 900000

def density (x : XY) := normalizedWeight (rad x)
def speedSq (x : XY) := p normalizedWeight (rad x)

theorem density_smooth : ContDiff ℝ ∞ density :=
  radial_smooth normalizedWeight_spec.2.1 normalizedWeight_spec.1.core

theorem density_mass : ∫ x, density x = 1 :=
  normalizedWeight_spec.1.disk_mass.trans normalizedWeight_spec.2.2

theorem density_support : Function.support density ⊆ closedRegion (3/2) := by
  intro x hx
  by_contra h
  change ¬ x.1^2+x.2^2 ≤ (3/2:ℝ)^2 at h
  apply hx
  exact normalizedWeight_spec.1.vacuum _ (le_sqrt_of_sq_le (by linarith))

theorem speed_smooth : ContDiff ℝ ∞ speedSq := by
  have h := normalizedWeight_spec.1
  have hc := h.smooth_p normalizedWeight_spec.2.1
  have h₀ : ∀ r ∈ Icc (0:ℝ) (1/3), p normalizedWeight |r| = p normalizedWeight |0| := by
    intro r hr
    rw [abs_of_nonneg hr.1,abs_zero,h.p_core hr.1 hr.2,h.p_core le_rfl (by norm_num)]
  have he : speedSq = fun x => p normalizedWeight |rad x| :=
    funext fun x => by rw [abs_of_nonneg (show 0 ≤ rad x from sqrt_nonneg _)]; rfl
  rw [he]
  exact radial_smooth hc h₀

lemma speed_forward {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    0 < p normalizedWeight (√r) := by
  have h := normalizedWeight_spec.1
  have hw := h.pos 0 ⟨le_rfl,zero_lt_one⟩
  exact lt_of_lt_of_le (by positivity : 0 < π*normalizedWeight 0/36)
    (h.clock_lower ⟨sqrt_nonneg _, Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith [hr.2]⟩⟩)

theorem spin {u : XY → XY} {k : NNReal} {ε t : ℝ}
    (h : LocalChart u k (closedRegion (3/2))) (he : 0 < ε) (he' : ε ≤ 1/24)
    (hX : ContDiff ℝ 2 (fun x => (deform u x).1))
    (eq : ∀ᵐ x ∂volume.restrict (closedRegion (3/2)),
      speedSq x * turnD (turnD (fun z => (deform u z).1)) x +
        signedField u (closedRegion (3/2)) density (radialPart ε 1 0) (deform u x) =
      t * ((1+ε*(deform u x).1)^3)⁻¹) : 0 < t := by
  have hs := measurableSet_closedRegion (3/2)
  have hpos : 0 < (volume.restrict (closedRegion (3/2))) (Function.support density) := by
    have hm : MeasurableSet (Function.support density) :=
      (isOpen_ne_fun density_smooth.continuous (continuous_const (y := (0:ℝ)))).measurableSet
    rw [Measure.restrict_apply hm,
      inter_eq_left.mpr density_support]
    have hi : Integrable density volume := density_smooth.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (compact_closedRegion _) density_support)
    exact (integral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ (fun x => show 0 ≤ density x from normalizedWeight_spec.1.nonneg (sqrt_nonneg _)))
      hi).mp (by rw [density_mass]; norm_num)
  have hw : ContDiff ℝ 1 (density * speedSq) := (density_smooth.mul speed_smooth).of_le (by simp)
  exact equilibrium_spin h hs he he' density_smooth.continuous
    (fun _ => normalizedWeight_spec.1.nonneg (sqrt_nonneg _)) hpos density_support hw
    (radial_turn (v := fun r => normalizedWeight r * p normalizedWeight r) hw) hX eq

def tubeData {Y : Disk → Disk} {ε δ B : ℝ} (he : 0 < ε) (hd : 0 < δ) (hb : ε * B < 1)
    (hB : ∀ a, radiusSq a ≤ 1 → |Y a 0| ≤ B)
    (hy : ContDiff ℝ ∞ Y) (hi : InjOn Y {a | radiusSq a ≤ 1})
    (hr : ∀ a, radiusSq a ≤ 1 → Function.Injective (fderiv ℝ Y a)) : TubeData :=
  ⟨Y,fun r => p normalizedWeight (√r),ε,δ,B,he,hd,hb,hB,hy,hi,hr,fun _ => speed_forward⟩

end Dust.Clock
