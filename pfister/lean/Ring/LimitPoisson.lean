import Ring.LimitSmooth
import Ring.LimitCompact
import Ring.CompactPoisson
noncomputable section
open MeasureTheory Filter Topology Set
namespace Dust.Spectral
set_option maxHeartbeats 800000
variable {n : ℕ} {K b : Space → ℝ} {C : ℝ}

open Real Dust.Finite
open scoped ContDiff
variable {ε : ℝ} {W : XY → XY}

def limitMetric (ε : ℝ) (W : XY → XY) := poissonMetric (sourceLimit ε W)

lemma limitMetric_component (ε : ℝ) (W : XY → XY) (x : Space) (i j : Index) :
    limitMetric ε W x i j =
      if i = j then 2 * rawPotential (limitDensity ε W) x else 0 := by
  unfold limitMetric poissonMetric rawPotential sourceLimit
  by_cases h : i = j
  · simp only [ite_eq_left h,mul_left_comm (gravKernel _) (-8 * π),integral_const_mul]
    field_simp
    ring
  simp [h]

variable (he : ε ∈ Ioc (0:ℝ) (1/24)) (hw : BaselineChart W)
include he hw

lemma limitMetric_smooth (i j : Index) :
    ContDiff ℝ ∞ (fun x => limitMetric ε W x i j) := by
  simp_rw [limitMetric_component]
  by_cases h : i = j
  · simp only [ite_eq_left h]
    exact contDiff_const.mul (compact_potential (limit_smooth he hw) (limit_compact he hw))
  simp only [ite_eq_right h]
  exact contDiff_const

lemma limit_source_decay : ∃ C : ℝ, 0 ≤ C ∧ DecaySource C (sourceLimit ε W) := by
  obtain ⟨M,hM,hb⟩ := compact_decay (limit_smooth he hw).continuous (limit_compact he hw)
  refine ⟨|-8*π| * M,by positivity,fun i j => ?_⟩
  by_cases h : i = j
  · simp only [sourceLimit,ite_eq_left h]
    refine ⟨continuous_const.mul (limit_smooth he hw).continuous,fun y => ?_⟩
    rw [abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb y) (abs_nonneg _)
  simp only [sourceLimit,ite_eq_right h,abs_zero]
  exact ⟨continuous_const,fun y => mul_nonneg (by positivity) (massWeight_nn y)⟩

theorem limitMetric_poisson (i j : Index) (x : Space) :
    spaceLap (fun y => limitMetric ε W y i j) x = sourceLimit ε W x i j := by
  obtain ⟨C,hc,hb⟩ := limit_source_decay he hw
  exact poisson_recover hc hb i j (limitMetric_smooth he hw i j) x

theorem limitMetric_expansion : FarExpansion (limitMetric ε W) (sourceLimit ε W) := by
  obtain ⟨C,hc,hb⟩ := limit_source_decay he hw
  exact poisson_expansion hc hb fun i j => (limitMetric_smooth he hw i j).differentiable (by simp)

end Dust.Spectral
