import Ring.SmallShape
noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set
namespace Dust.Spectral
variable {a : ℝ} {n : ℕ}
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 2048

theorem flat_neighborhood (ha : 1 < a-1) (hn : a ≤ 2*n) :
    let h : 1 < a := by linarith
    let f := restrictedFlat ha hn (referenceCap ha)
    ∀ᶠ V : DiskVector h in 𝓝 0,
      let x := referenceInput ha + changeShape ha V
      ContDiffAt ℝ 1 f x ∧
      DiskForceEq h (diskResult h (f x)) (vectorValue h V) density (flatPart 1 0) (flatPart 0 1) ∧
      (Reflection h V → diskResult h (f x) ∈ mirrorDisk h) := by
  intro h f
  obtain ⟨η,hη,hc⟩ := restricted_c1 ha hn (referenceCap ha)
  obtain ⟨_,_,he⟩ := hc.exists
  filter_upwards [small_shape ha,(isOpen_lt continuous_norm continuous_const).mem_nhds
    (show ‖(0 : DiskVector h)‖ < η by simpa using hη)] with V hs hv
  let x := referenceInput ha + changeShape ha V
  have hx : (diskArgs ha x).1 = V := zero_add V
  have hw : (diskArgs ha x).2 = diskDensity ha := add_zero _
  have hm : ‖(diskArgs ha x).2‖ < referenceCap ha := by rw [hw]; exact lt_add_one _
  obtain ⟨_,hd,_,hf⟩ := he x (hx ▸ hv) hm
  rw [hx,hw,diskDensity_eq] at hf
  exact ⟨hd,hf,fun hr => mirror_flat (shape_c1 (lift_shape ha (V,diskDensity ha))).continuous hs hr hf⟩

end Dust.Spectral
