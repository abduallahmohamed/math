import Ring.ShiftBranch
noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set
namespace Dust.Spectral
variable {a r : ℝ}
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096

theorem shift_shape_compat {hr : 1 < r} {ha : 1 < a} (l : a ≤ r)
    {U : XY → XY} {V : XY → DiskVector hr} {W : XY → DiskVector ha}
    (hv : ∀ v : XY, rad v ≤ 1/2 → ∀ x ∈ closedRegion 2,
      deform (vectorValue hr (V v)) x = deform U (x+v))
    (hw : ∀ v : XY, rad v ≤ 1/2 → ∀ x ∈ closedRegion 2,
      deform (vectorValue ha (W v)) x = deform U (x+v)) :
    (lowerVector hr ha l ∘ V) =ᶠ[𝓝 (0 : XY)] W := by
  have ha0 : rad (0:XY) < 1/2 := by norm_num [rad]
  filter_upwards [rad_cont.continuousAt.eventually (gt_mem_nhds ha0)] with v h
  apply vectorValue_ext
  intro x hx
  rw [Function.comp_apply,lowerVector_value hr ha l _ hx]
  exact add_left_cancel ((hv v (le_of_lt h) x hx).trans (hw v (le_of_lt h) x hx).symm)
end Dust.Spectral
