import Ring.SpatialMass
noncomputable section
open Dust.Finite Dust.Clock Dust.RelMotion Real Set Filter Topology
open scoped ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 1800000
variable {δ ε t : ℝ} {W V : XY → XY} {H : XY → Tensor} {f : Dust.Fields}

open MeasureTheory

def limitLabel (ε : ℝ) (W : XY → XY) (a : XY) :=
  density a / (2 * radiusAt ε W a * ε^2 * areaAt W a)

def limitDensity (ε : ℝ) (W : XY → XY) :=
  spatialDensity ε (revolve ε (undo W)) (limitLabel ε W)

theorem limit_mass (he : ε ∈ Ioc (0:ℝ) (1/24)) (hw : BaselineChart W) :
    (∫ x, limitDensity ε W x) = π := by
  have hs (θ : ℝ) (x : Space) : limitDensity ε W (spin θ x) = limitDensity ε W x := by
    simp only [limitDensity,spatialDensity,revolve_spin,sectionAt_spin]
  have hv (a : XY) (ha : 1 ≤ rad a) : limitLabel ε W a = 0 := by
    have hz : density a = 0 := normalizedWeight_spec.1.vacuum _ ha
    simp [limitLabel,hz]
  have hi := slice_mass he hw hv (k:=fun _ => 1) (K:=fun _ => 1) (fun _ _ => rfl)
  simp only [one_mul,mul_one] at hi
  rw [cyl_integral_all hs]
  unfold limitDensity
  rw [hi]
  have hm (a : XY) :
      limitLabel ε W a * ((1 + ε * (deform W a).1) * ε^2 * (fderiv ℝ (deform W) a).det) =
        (1/2:ℝ) * density a := by
    rcases lt_or_ge (rad a) 1 with ha|ha
    · have hr : 0 < radiusAt ε W a := meridian_positive hw he (by linarith)
      have hj : 0 < areaAt W a := hw.small.positive a
      change limitLabel ε W a * (radiusAt ε W a * ε^2 * areaAt W a) = _
      unfold limitLabel
      have := he.1
      field_simp
    · have hz : density a = 0 := normalizedWeight_spec.1.vacuum _ ha
      rw [hv a ha,hz,zero_mul,mul_zero]
  simp_rw [hm]
  rw [integral_const_mul,density_mass]
  ring

lemma limit_integrable (he : ε ∈ Ioc (0:ℝ) (1/24)) (hw : BaselineChart W) :
    Integrable (limitDensity ε W) := by
  by_contra hi
  exact pi_ne_zero ((limit_mass he hw).symm.trans (integral_undef hi))

theorem spatial_source_zero {R : ℝ} (hr : 0 < R) (L ε J w : ℝ) (v : XY) (A : Tensor)
    (i j : Fin 3) :
    scaledMatter 0 R L ε J w v A i.succ j.succ =
      if i = j then -8 * π * (w / (2 * R * ε^2 * J)) else 0 := by
  rw [matter_zero hr]
  have hl (k : Fin 3) : lower RelMotion.flat (basis 0) k.succ = 0 := by
    simp [lower,flat_eq,Dust.flat,basis,Pi.single_apply]
  rw [matterRhs,hl,hl,flat_eq]
  by_cases h : i = j <;> simp [Dust.flat,h]
  ring
end Dust.Spectral
