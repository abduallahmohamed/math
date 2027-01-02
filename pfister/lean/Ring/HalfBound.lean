import Ring.ShiftMajorant
import Ring.HalfSlope
noncomputable section
open MeasureTheory Filter Topology Set
namespace Dust.Spectral
set_option maxHeartbeats 800000
variable {n : ℕ} {K b : Space → ℝ} {C : ℝ}

lemma half_measurable (mb : Continuous b) (v x : Space) (t : ℝ) :
    Measurable (fun z => halfSlope v t z * b (x-z)) := by
  have hr := radial_cont.measurable
  have hm := mb.measurable
  unfold halfSlope gravKernel
  fun_prop

theorem half_bound (hc : 0 ≤ C) (hb : ∀ y, |b y| ≤ C * massWeight y)
    (k : Fin 3) (x : Space) {u : ℝ → Space} (hu : Tendsto u (𝓝[≠] (0:ℝ)) (𝓝 0))
    (s : ℝ → ℝ) :
    ∃ g : Space → ℝ, Integrable g ∧ ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ᵐ z,
      ‖halfSlope (axisStep k) (s t) z * b (x + u t - z)‖ ≤ g z := by
  obtain ⟨g,hi,hg⟩ := shift_majorant hc hb x
  refine ⟨g,hi,?_⟩
  have hr : radial 0 < 1 := by simp [radial,radiusSq,Dust.xy]
  filter_upwards [((radial_cont.tendsto _).comp hu).eventually (gt_mem_nhds hr)] with t ht
  filter_upwards [Measure.ae_ne volume (0 : Space)] with z hz
  rw [Real.norm_eq_abs,abs_mul]
  exact (mul_le_mul_of_nonneg_right (halfSlope_bound k (s t) hz) (abs_nonneg _)).trans
    (hg _ (le_of_lt ht) z)

end Dust.Spectral
