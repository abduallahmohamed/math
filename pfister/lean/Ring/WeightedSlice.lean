import Ring.SpinAverage
import Ring.OrbitMeanInvariant
noncomputable section
open Dust.Finite Dust.Clock Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 1000000
variable {ε t : ℝ} {W : XY → XY}

lemma limit_axial (ε : ℝ) (W : XY → XY) (θ : ℝ) (x : Space) :
    limitDensity ε W (spin θ x) = limitDensity ε W x := by
  simp only [limitDensity,spatialDensity,revolve_spin,sectionAt_spin]

lemma weighted_slice (he : ε ∈ Ioc (0:ℝ) (1/24)) (hw : BaselineChart W)
    (g : Space → ℝ) (hg : ∀ θ x, g (spin θ x) = g x) :
    (∫ y, limitDensity ε W y * g y) =
      π * (∫ a, density a * g (atMeridian ε W a)) := by
  have hv (a : XY) (ha : 1 ≤ rad a) : limitLabel ε W a = 0 := by
    have hz : density a = 0 := normalizedWeight_spec.1.vacuum _ ha
    simp [limitLabel,hz]
  rw [cyl_integral_all (f:=fun y => limitDensity ε W y * g y)
    (fun θ x => by rw [limit_axial,hg])]
  unfold limitDensity
  rw [slice_mass he hw hv (k:=g) (K:=fun a => g (atMeridian ε W a)) (fun _ _ => rfl)]
  rw [mul_comm 2 π,mul_assoc,← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with a

  rcases lt_or_ge (rad a) 1 with ha|ha
  · have hr : 0 < radiusAt ε W a := meridian_positive hw he (by linarith)
    have hj : 0 < areaAt W a := hw.small.positive a
    change 2 * (limitLabel ε W a * (g (atMeridian ε W a) * radiusAt ε W a *
      ε^2 * areaAt W a)) = _
    unfold limitLabel
    have := he.1
    field_simp
  · have hz : density a = 0 := normalizedWeight_spec.1.vacuum _ ha
    simp [hv a ha,hz]
end Dust.Spectral
