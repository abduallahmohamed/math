import Ring.AxisIsolation

noncomputable section
open Filter Topology
namespace Dust.Star

variable {F : Fields} {T : Tube}

/-- Elementary flatness follows from the star equations and symmetry alone. -/
theorem axis_flatness (h : Star F T) (z : ℝ) :
    Tendsto (fun r : ℝ =>
      pairing (F.g (axisRay z r)) (axial (axisRay z r)) (axial (axisRay z r)) /
      (r^2 * F.g (axisRay z r) 1 1)) (𝓝[≠] 0) (𝓝 1) := by
  have hr : Continuous (axisRay z) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [axisRay] <;> fun_prop
  have he := (axis_isotropic h.symmetry h.symmetric (axisRay z 0) rfl rfl).1
  have hp := h.spacelike (axisRay z 0) (basis 1) (by simp [basis])
    (fun hz => by simpa [basis] using congrFun hz 1)
  rw [pairing_basis] at hp
  have ht (i : Index) : Tendsto (fun r => F.g (axisRay z r) i i) (𝓝[≠] 0)
      (𝓝 (F.g (axisRay z 0) i i)) :=
    (((h.smoothMetric i i).continuous.comp hr).tendsto 0).mono_left nhdsWithin_le_nhds
  have hl := (ht 2).div (ht 1) hp.ne'
  rw [← he,div_self hp.ne'] at hl
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin] with r hn
  have hn' : r ≠ (0:ℝ) := hn
  rw [Pi.div_apply,ray_pairing,mul_div_mul_left _ _ (pow_ne_zero 2 hn')]

/-- The angle of approach may vary arbitrarily with the radius. -/
theorem axis_flatness_spin (h : Star F T) (z : ℝ) (θ : ℝ → ℝ) :
    Tendsto (fun r : ℝ =>
      let x := spin (θ r) (axisRay z r)
      let e := liftSpin (θ r) (basis 1)
      pairing (F.g x) (axial x) (axial x) / (r^2 * pairing (F.g x) e e))
      (𝓝[≠] 0) (𝓝 1) := by
  simp only [axial_spin,h.symmetry,pairing_basis]
  exact h.axis_flatness z

end Dust.Star
#print axioms Dust.Star.axis_flatness
#print axioms Dust.Star.axis_flatness_spin
