import Ring.ShiftStrong
import Ring.DiskDensity
import Ring.TurnIsometry

noncomputable section
open Dust.Finite Filter Topology MeasureTheory
namespace Dust.Spectral
variable {r : ℝ}
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

/-- Projection provides a global continuous extension of the local translations.
For shifts of norm at most one half the projection is exactly the identity. -/
def weightProject (h : 1 < r) : Coeff →L[ℝ] WeightH h :=
  (vanish h (closedRegion (3/2))ᶜ).orthogonalProjectionOnto.comp
    (realPlane h).orthogonalProjectionOnto

lemma weightProject_id (h : 1 < r) (w : WeightH h) :
    weightProject h w.val.val = w := by
  unfold weightProject
  rw [ContinuousLinearMap.comp_apply,Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

def shiftDensity (h : 1 < r) (v : Plane) : WeightH h :=
  weightProject h (planeShift v (diskDensity h).val.val)

theorem shiftDensity_continuous (h : 1 < r) : Continuous (shiftDensity h) :=
  (weightProject h).continuous.comp (planeShift_strong _)

@[simp] theorem shiftDensity_zero (h : 1 < r) : shiftDensity h 0 = diskDensity h := by
  have he (x : Coeff) : planeShift 0 x = x := by
    apply sobolevEmbed_injective h
    ext p : 1
    rw [planeShift_apply,add_zero]
  rw [shiftDensity,he,weightProject_id]

lemma shiftDensity_read (h : 1 < r) (v : Plane) (p : XY) :
    realAt h (Finite.xy.symm p) (planeShift v (diskDensity h).val.val) =
      Clock.density (p + Finite.xy v) := by
  rw [← diskDensity_eq h]
  change (sobolevEmbed h (planeShift v (diskDensity h).val.val) (Finite.xy.symm p)).re =
    (sobolevEmbed h (diskDensity h).val.val (Finite.xy.symm (p + Finite.xy v))).re
  rw [planeShift_apply,map_add Finite.xy.symm,Finite.xy.symm_apply_apply]

lemma density_gap {v : Plane} (hv : ‖v‖ ≤ 1/2) (p : XY) (hp : p ∉ closedRegion (3/2)) :
    Clock.density (p + Finite.xy v) = 0 := by
  have h : 3/2 < ‖Finite.xy.symm p‖ := by
    have hh := xy_norm_sq (Finite.xy.symm p)
    rw [Finite.xy.apply_symm_apply] at hh
    change ¬ p.1^2 + p.2^2 ≤ (3/2:ℝ)^2 at hp
    nlinarith [norm_nonneg (Finite.xy.symm p)]
  apply Clock.normalizedWeight_spec.1.vacuum
  rw [← Finite.xy.apply_symm_apply (p + Finite.xy v),xy_rad_eq_norm,map_add,Finite.xy.symm_apply_apply]
  have ht := norm_sub_norm_le (Finite.xy.symm p) (-v)
  rw [norm_neg,sub_neg_eq_add] at ht
  linarith

theorem shiftDensity_coeff (h : 1 < r) {v : Plane} (hv : ‖v‖ ≤ 1/2) :
    (shiftDensity h v).val.val = planeShift v (diskDensity h).val.val := by
  let x := planeShift v (diskDensity h).val.val
  have hx : x ∈ realPlane h := by
    intro p
    unfold x
    rw [planeShift_apply]
    exact (diskDensity h).val.property _
  have hy : (⟨x,hx⟩ : realPlane h) ∈ vanish h (closedRegion (3/2))ᶜ := by
    intro p hp
    exact (shiftDensity_read h v p).trans (density_gap hv p hp)
  let w : WeightH h := ⟨_,hy⟩
  change (weightProject h w.val.val).val.val = w.val.val
  rw [weightProject_id]

theorem shiftDensity_apply (h : 1 < r) {v : Plane} (hv : ‖v‖ ≤ 1/2) (p : XY) :
    weightValue h (shiftDensity h v) p = Clock.density (p + Finite.xy v) := by
  rw [weightValue,shiftDensity_coeff h hv,shiftDensity_read]

theorem shiftDensity_mass (h : 1 < r) {v : Plane} (hv : ‖v‖ ≤ 1/2) :
    ∫ p, weightValue h (shiftDensity h v) p = 1 := by
  simp_rw [shiftDensity_apply h hv]
  exact (integral_add_right_eq_self Clock.density (Finite.xy v)).trans Clock.density_mass

theorem shiftDensity_norm (h : 1 < r) {v : Plane} (hv : ‖v‖ ≤ 1/2) :
    ‖shiftDensity h v‖ = ‖diskDensity h‖ := by
  change ‖(shiftDensity h v).val.val‖ = _
  rw [shiftDensity_coeff h hv,planeShift_norm]
  rfl

theorem shiftDensity_tendsto (h : 1 < r) :
    Tendsto (shiftDensity h) (𝓝 0) (𝓝 (diskDensity h)) := by
  simpa using (shiftDensity_continuous h).tendsto 0

theorem shiftDensity_local (h : 1 < r) :
    ∀ᶠ v in 𝓝 (0 : Plane), ∀ p, weightValue h (shiftDensity h v) p =
      Clock.density (p + Finite.xy v) := by
  filter_upwards [Metric.closedBall_mem_nhds (0 : Plane) (by norm_num : (0:ℝ) < 1/2)] with v hv
  rw [Metric.mem_closedBall,dist_zero_right] at hv
  exact shiftDensity_apply h hv

/-- Same Cartesian label parameter as the simultaneous placement shift. -/
theorem shift_density (h : 1 < r) :
    ∃ W : XY → WeightH h, Continuous W ∧ W 0 = diskDensity h ∧
      ∀ᶠ v in 𝓝 (0 : XY), ∀ x, weightValue h (W v) x = Clock.density (x + v) := by
  refine ⟨shiftDensity h ∘ Finite.xy.symm,
    (shiftDensity_continuous h).comp Finite.xy.symm.continuous, by simp, ?_⟩
  have ht : Tendsto Finite.xy.symm (𝓝 0) (𝓝 0) := by
    simpa using Finite.xy.symm.continuous.tendsto 0
  filter_upwards [ht.eventually (shiftDensity_local h)] with v hv
  simpa using hv

end Dust.Spectral
