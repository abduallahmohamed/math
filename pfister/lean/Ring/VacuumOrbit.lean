import Ring.CollarVacuum
import Ring.OrbitAdmissible
import Ring.OrbitSmooth
noncomputable section
open Dust.Finite Dust.Clock MeasureTheory Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 430000
variable {s ε : ℝ} {Y : XY → XY}

set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

theorem vacuum_orbit {δ t : ℝ} {W : XY → XY} {U : Metric}
    (he : ε ∈ Ioc (0:ℝ) (1/24)) (hw : ChartOK W) (hd : ContDiff ℝ 2 W)
    (hc : ∀ p ∈ closedRegion 2,
      RelMotion.ClockRegion δ (radiusAt ε W p) (sectionVelocity W p) (U (atMeridian ε W p)) ∧
      (trialMetric δ U (atMeridian ε W p)).det ≠ 0)
    (hu : VacuumRegular δ ε t W U) : CollarSmooth δ ε t W U := by
  intro r s
  let a := turnXY s (r.val,0)
  have hrad : rad a = r.val := by
    unfold a
    rw [rad_turnXY]
    simp [rad,Real.sqrt_sq (show 0 ≤ r.val by linarith [r.property.1])]
  have hx : ContDiff ℝ 2 (deform W) := contDiff_id.add hd
  have hp : rad a ≤ 2 := hrad.trans_le r.property.2
  obtain ⟨hclock,hdet⟩ := hc a (Real.sqrt_le_iff.mp hp).2
  have hv := hu _ (collar_vacuum he hw hx.continuous (by linarith [r.property.1] : 3/2 < rad a) hp δ t U)
  let p := (r.val,orbitInput r.val W a)
  let X := fun q : ℝ × OrbitState => (![1 + ε * q.2.1.1,0,ε * q.2.1.2] : Space)
  have hX : Continuous X := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [X] <;> fun_prop
  have hv' : RelMotion.ClockRegion δ (1 + ε * p.2.1.1)
      (Real.sqrt (speedSq (p.1,0)) • p.2.2) (U (X p)) := by
    change RelMotion.ClockRegion δ (radiusAt ε W a)
      (Real.sqrt (speedSq (r.val,0)) • (Real.sqrt (speedSq (r.val,0)))⁻¹ • sectionVelocity W a)
      (U (atMeridian ε W a))
    rw [smul_inv_smul₀ (Real.sqrt_pos.mpr (clock_positive _)).ne']
    exact hclock
  have hq := orbit_admissible (ε := ε) (p := p) (U := U) hv' hdet hv.self_of_nhds
  rw [← orbitInput_eq hd]
  filter_upwards [hq,(hX.tendsto p).eventually hv] with q hq' hsm
  exact orbitField_smooth (p := q) hq'.1 hq'.2 hsm

end Dust.Spectral.Spatial
