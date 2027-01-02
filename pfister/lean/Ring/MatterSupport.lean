import Ring.SpatialMatterRhs

noncomputable section
open Dust.Finite Dust.Clock Dust.RelMotion Real Set
namespace Dust.Spectral
variable {ε : ℝ} {W : XY → XY}

theorem spatialMatterRhs_outside (he : ε ∈ Ioc (0:ℝ) (1/24))
    (hw : Function.Bijective (deform W)) (ho : ∀ a, 3 < rad a → W a = 0)
    (δ t : ℝ) (U : Metric) {p : Space} (hp : p ∉ fixedBox) :
    spatialMatterRhs δ ε t W U p = 0 := by
  have hu (a : XY) (ha : 3 < rad a) : undo W a = a := by
    have h : deform W a = a := by simp [deform,ho a ha]
    have hl : undo W (deform W a) = a := Function.leftInverse_invFun hw.1 a
    rwa [h] at hl
  have hv : 1 ≤ rad (sectionAt ε p) :=
    le_of_not_gt fun h => hp (section_box he (by linarith))
  have hz : spatialScaledDensity δ ε t W U p = 0 := by
    unfold spatialScaledDensity spatialDensity
    rw [revolve_outside he hu hp]
    change density (sectionAt ε p) / _ = 0
    rw [show density (sectionAt ε p) = 0 from normalizedWeight_spec.1.vacuum _ hv, zero_div]
  ext i j
  simp [spatialMatterRhs,matterRhs,hz]

theorem fixedBox_radial_lt {p : Space} (hp : p ∈ fixedBox) : radial p < 4 := by
  have h (i : Fin 3) : p i ^ 2 ≤ 4 := by
    have hl : -2 ≤ p i := hp.1 i
    have hu : p i ≤ 2 := hp.2 i
    nlinarith
  change Real.sqrt (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) < 4
  exact Real.sqrt_lt' (by norm_num) |>.mpr (by linarith [h 0,h 1,h 2])

theorem spatialMatterRhs_far (he : ε ∈ Ioc (0:ℝ) (1/24))
    (hw : Function.Bijective (deform W)) (ho : ∀ a, 3 < rad a → W a = 0)
    (δ t : ℝ) (U : Metric) {p : Space} (hp : 4 ≤ radial p) :
    spatialMatterRhs δ ε t W U p = 0 :=
  spatialMatterRhs_outside he hw ho δ t U (fun h => hp.not_gt (fixedBox_radial_lt h))

end Dust.Spectral
