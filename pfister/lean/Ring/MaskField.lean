import Ring.MaskSmooth
import Ring.MaskIntegral

open Dust.Finite Set Filter Topology MeasureTheory Metric
open scoped ContDiff
noncomputable section
namespace Dust.Spectral

def avgField (μ : Measure XY) (f : XY × XY → ℝ) (x : XY) :=
  ∫ y in closedRegion 2, f (x,y) ∂μ

def targetMap (n : ℕ) : ((XY × XY) [×n]→L[ℝ] ℝ) →L[ℝ] (XY [×n]→L[ℝ] ℝ) :=
  ContinuousMultilinearMap.compContinuousLinearMapL (fun _ => ContinuousLinearMap.inl ℝ XY XY)

theorem avg_orders {f : XY × XY → ℝ}
    (hf : ∀ p : XY × XY, p.2 ∈ closedRegion 2 → ContDiffAt ℝ ∞ f p)
    (n : ℕ) (μ : Measure XY) [IsFiniteMeasure μ] (x : XY) :
    iteratedFDeriv ℝ n (avgField μ f) x =
      targetMap n (∫ y in closedRegion 2, iteratedFDeriv ℝ n f (x,y) ∂μ) := by
  have hc (m : ℕ) : ContinuousOn (iteratedFDeriv ℝ m f)
      (closedBall x 1 ×ˢ closedRegion 2) :=
    fun p hp => ((hf p hp.2).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
  choose C hC using fun m => ((isCompact_closedBall x 1).prod
    (compact_closedRegion 2)).exists_bound_of_continuousOn (hc m)
  have ht : HasFTaylorSeriesUpToOn ∞ f (ftaylorSeries ℝ f)
      (ball x 1 ×ˢ closedRegion 2) := by
    refine ⟨fun _ _ => by simp [ftaylorSeries], ?_, ?_⟩
    · intro m hm p hp
      change HasFDerivWithinAt (iteratedFDeriv ℝ m f)
        (iteratedFDeriv ℝ (m+1) f p).curryLeft _ _
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
      exact ((hf p hp.2).differentiableAt_iteratedFDeriv hm).hasFDerivAt.hasFDerivWithinAt
    · exact fun m _ => (hc m).mono (prod_mono_left ball_subset_closedBall)
  have h := hasFTaylorSeriesUpToOn_setIntegral_of_le_const
    (F := fun z y => f (z,y)) (C := C) isOpen_ball (compact_closedRegion 2).isSeparable
    (measurableSet_closedRegion 2) (measure_ne_top μ _) ht
    (fun z hz y hy i _ => hC i (z,y) ⟨ball_subset_closedBall hz,hy⟩)
  have hx := mem_ball_self (x := x) (by norm_num : (0:ℝ) < 1)
  have eq := h.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := n) (by simp)
    isOpen_ball.uniqueDiffOn hx
  rw [iteratedFDerivWithin_of_isOpen _ isOpen_ball hx] at eq
  rw [← (targetMap n).integral_comp_comm (joint_integrable hf n μ x)]
  exact eq.symm

theorem field_orders {a b : ℝ} (hu : a^2+b^2 ≤ 1) (n : ℕ)
    {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ (μ : Measure XY) [IsFiniteMeasure μ],
      μ.real (closedRegion 2) ≤ M → ∀ x : XY,
      ‖iteratedFDeriv ℝ n (avgField μ (masked
          (fun r => sample id (radialPart e a b) r.2 r.1))) x -
        iteratedFDeriv ℝ n (avgField μ (masked (flatPair a b))) x‖ < δ := by
  have h := masked_integral_orders hu
    (fun _ he hu _ hp => masked_radial a b he hu hp)
    (fun _ hp => masked_flat a b hp) n hM
    (show 0 < δ/(‖targetMap n‖+1) by positivity)
  filter_upwards [h, self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1/24))]
    with e he he0 he1
  intro μ hμ hm x
  rw [avg_orders (fun _ hp => masked_radial a b he0 he1.le hp),
    avg_orders (fun _ hp => masked_flat a b hp), ← map_sub]
  apply lt_of_le_of_lt ((targetMap n).le_opNorm _)
  have hb := (lt_div_iff₀ (by positivity : 0 < ‖targetMap n‖+1)).mp (he μ hm x)
  rw [mul_comm, add_mul, one_mul] at hb
  exact lt_of_le_of_lt (le_add_of_nonneg_right (norm_nonneg _)) hb
end Dust.Spectral
