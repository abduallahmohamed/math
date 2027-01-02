import Ring.SmallRecovery
import Ring.TinyCut
import Ring.CutRecover
noncomputable section
open Filter Topology Set MeasureTheory
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 800000

/-- The input to the recovery operator is the Laplacian alone. The same bounded
operator works for all real functions supported inside this fixed ball. -/
theorem local_lap_inverse :
    ∃ r : ℝ, 0 < r ∧ ∃ B : ScalarOp,
      ∀ (f : Space → ℝ), ContDiff ℝ 2 f → (∀ p, r ≤ ‖p‖ → f p = 0) →
        ∀ y, LocalRep 2 y (spaceLap f) → LocalRep 4 (B y) f := by
  let T := lapLift 4 (n := 2) (by norm_num)
  obtain ⟨η,hη,hs⟩ := small_recovery T
  let A := ‖sobolevEmbed (s:=4) (by norm_num)‖
  have ha : 0 ≤ A := norm_nonneg _
  have hp : 0 < η / (A+1) := by positivity
  obtain ⟨χ,hd,hc,hχ,hsmall⟩ := tiny_cut (pow_pos hp 2)
  obtain ⟨M,hM,hb⟩ := cut_recover hd hc
  have hlt : ‖M‖ < η := by
    apply lt_of_le_of_lt hb
    have hh := (Real.sqrt_lt (by exact integral_nonneg fun _ => sq_nonneg _) hp.le).mpr hsmall
    have hq := (lt_div_iff₀ (by linarith : 0 < A+1)).mp hh
    change Real.sqrt (∫ p, (χ p)^2) * A < η
    nlinarith [Real.sqrt_nonneg (∫ p, (χ p)^2)]
  obtain ⟨B,hB⟩ := hs M hlt
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hχ
  refine ⟨r,hr,B,?_⟩
  intro f hf hz y hy
  have hcomp : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Space) r)
    intro p h
    rw [Metric.mem_closedBall,dist_zero_right]
    exact le_of_not_gt fun h' => h (hz p h'.le)
  obtain ⟨a,ha'⟩ := compact_coeff hf.continuous hcomp
  have hy' : LocalRep (4-2) y (spaceLap f) := by norm_num; exact hy
  let x := T (a,y)
  have hx : LocalRep 4 x f := lapLift_spec (n:=2) (by norm_num) hf hcomp ha' hy'
  have hfix : LocalRep 0 (M x) f := by
    have he : (fun p => χ p * (sobolevEmbed (s:=4) (by norm_num) x (WithLp.toLp 2 p)).re) = f := by
      funext p
      rw [rep_value hx (by norm_num) hf.continuous,Complex.ofReal_re,WithLp.ofLp_toLp]
      by_cases h : ‖p‖ < r
      · have ho : χ p = 1 := hball (Metric.mem_ball.mpr (by rwa [dist_zero_right]))
        rw [ho,one_mul]
      rw [hz p (le_of_not_gt h),mul_zero]
    exact he ▸ hM x
  have hm : M x = a := represent_injective 0 (rep_unique hfix ha')
  rw [hB x y (by rw [hm])]
  exact hx

end Dust.Spectral.Spatial
