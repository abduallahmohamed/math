import Ring.RadialWeights
import Ring.JetPrimitive
noncomputable section
open Dust.Clock Dust.Finite Set Real
open scoped ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

def startWeight (m : ℕ) (r : ℝ) := q normalizedWeight r * r^m

lemma startWeight_smooth (m : ℕ) : ContDiff ℝ ∞ (startWeight m) :=
  (contDiff_const.mul normalizedWeight_spec.2.1).mul (contDiff_id.pow m)

def doublePrimitive (N m : ℕ) : Family (JetData N) (N+2) :=
  let A := (jetPrimitive N).weight (startWeight m) ((startWeight_smooth m).of_le (by simp))
  let B := (A.primitive 0).weight (slopeWeight m) ((slopeWeight_smooth m).of_le (by simp))
  (B.primitive (1/3)).weight (endWeight m) ((endWeight_smooth m).of_le (by simp))

lemma double_apply (N m : ℕ) (u : JetData N) (r : ℝ) :
    (doublePrimitive N m).val u r = endWeight m r *
      (∫ s in (1/3:ℝ)..r, slopeWeight m s *
        (∫ t in (0:ℝ)..s, startWeight m t * (jetPrimitive N).val u t)) := rfl

lemma double_zero (N m : ℕ) (u : JetData N) (r : ℝ) (hr : 0 < r) (hs : r ≤ 1/3) :
    (doublePrimitive N m).val u r = 0 := by
  rw [double_apply]
  have he : (∫ s in (1/3:ℝ)..r, slopeWeight m s *
      (∫ t in (0:ℝ)..s, startWeight m t * (jetPrimitive N).val u t)) =
      ∫ _s in (1/3:ℝ)..r, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro s ht
    rw [uIcc_comm,uIcc_of_le hs] at ht
    dsimp only
    rw [slopeWeight_zero m s ⟨hr.le.trans ht.1,ht.2⟩,zero_mul]
  rw [he]
  simp

lemma double_formula (N m : ℕ) (u : JetData N) (f : ℝ → ℝ)
    (hu : ∀ t ∈ Icc (0:ℝ) 2, (jetPrimitive N).val u t = f t)
    (r : ℝ) (hr : r ∈ Icc (1/3:ℝ) 2) :
    (doublePrimitive N m).val u r =
      r^m / (r*p normalizedWeight r) * (∫ s in (1/3:ℝ)..r, -radialSlope m f s) := by
  rw [double_apply,endWeight,safeP,safeR_eq hr.1]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le hr.1] at hs
  have he : (∫ t in (0:ℝ)..s, startWeight m t * (jetPrimitive N).val u t) =
      ∫ t in (0:ℝ)..s, q normalizedWeight t * t^m * f t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by linarith [hs.1] : 0 ≤ s)] at ht
    dsimp only
    rw [hu t ⟨ht.1,ht.2.trans (hs.2.trans hr.2)⟩,startWeight]
  dsimp only
  rw [he]
  unfold slopeWeight endWeight safeP radialSlope innerMode moment
  rw [safeR_eq hs.1]
  ring

end Dust.Spectral
