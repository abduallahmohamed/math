import Ring.FieldMirror
import Ring.SourceSubspace
noncomputable section
open Dust.Finite Dust.Clock MeasureTheory Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 430000
variable {s ε : ℝ} {Y : XY → XY}

open Dust.RelMotion
variable {W : XY → XY} {U : Metric} {δ t : ℝ}
set_option maxHeartbeats 800000

def mirrorSpace (hs : 3/2 < s-1) (r : ℝ) : Submodule ℝ (SourceArray hs r) where
  carrier := {b | FieldMirror (branchMetric hs r 0 b)}
  zero_mem' := by
    change FieldMirror (branchMetric hs r 0 0)
    intro x
    ext i j
    simp [branchMetric,movingDensity,reflectMetric]
  add_mem' := by
    intro a b ha hb
    change FieldMirror (branchMetric hs r 0 (a + b))
    rw [branchMetric_add]
    intro x
    ext i j
    simp only [Pi.add_apply,Matrix.add_apply,reflectMetric,
      FieldMirror.apply (B := branchMetric hs r 0 a) ha,
      FieldMirror.apply (B := branchMetric hs r 0 b) hb,mul_add]
  smul_mem' := by
    intro c b hb
    change FieldMirror (branchMetric hs r 0 (c • b))
    rw [branchMetric_smul]
    intro x
    ext i j
    simp only [Pi.smul_apply,Matrix.smul_apply,smul_eq_mul,reflectMetric,
      FieldMirror.apply (B := branchMetric hs r 0 b) hb]
    ring

theorem mirrorSpace_closed (hs : 3/2 < s-1) (r : ℝ) :
    IsClosed (mirrorSpace hs r : Set (SourceArray hs r)) := by
  have hc := branchMetric_continuous_entry hs r 0
  have hh : (mirrorSpace hs r : Set (SourceArray hs r)) =
      {b | ∀ x i j, branchMetric hs r 0 b (flipSpace x) i j =
        futureSign i * futureSign j * branchMetric hs r 0 b x i j} := by
    ext b
    exact ⟨fun h => FieldMirror.apply (B := branchMetric hs r 0 b) h,
      fun h x => Matrix.ext (h x)⟩
  rw [hh]
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_eq (hc (flipSpace x) i j) (continuous_const.mul (hc x i j))

instance mirrorSpace_complete (hs : 3/2 < s-1) (r : ℝ) :
    CompleteSpace (mirrorSpace hs r) :=
  @IsClosed.completeSpace_coe _ _ _ _ (mirrorSpace_closed hs r)

end Dust.Spectral.Spatial
