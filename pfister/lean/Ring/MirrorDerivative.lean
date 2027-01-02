import Ring.MirrorForce

noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set MeasureTheory
namespace Dust.Spectral
variable {a : ℝ} {n : ℕ}
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 2048

def outputMap (h : 1 < a) : DiskOutput h →L[ℝ] DiskVector h :=
  ContinuousLinearMap.id ℝ (DiskVector h)

lemma mirror_deriv (h : 1 < a) {f : ℝ → DiskVector h} {v : DiskVector h}
    (hd : HasDerivAt f v 0) (hm : ∀ᶠ t in 𝓝 0, f t ∈ mirrorDisk h) :
    v ∈ mirrorDisk h := by
  apply (mirror_closed h).mem_of_tendsto hd.tendsto_slope
  filter_upwards [hm.filter_mono nhdsWithin_le_nhds] with t ht
  rw [slope_def_module]
  exact (mirrorDisk h).smul_mem _ ((mirrorDisk h).sub_mem ht hm.self_of_nhds)

theorem mirror_gravity (ha : 1 < a-1) (hn : a ≤ 2*n)
    (V : DiskVector (show 1 < a by linarith)) :
    let h : 1 < a := by linarith
    Reflection h V → diskResult h (gravityMap ha hn V) ∈ mirrorDisk h := by
  intro h hm
  let F := restrictedFlat ha hn (referenceCap ha)
  let P := fun t : ℝ => referenceInput ha + t • shiftInput ha V
  have hp : HasDerivAt P (shiftInput ha V) 0 := by
    simpa only [one_smul] using
      (((hasDerivAt_id' (0:ℝ)).smul_const (shiftInput ha V)).const_add (referenceInput ha))
  have hf : HasFDerivAt F (fderiv ℝ F (referenceInput ha)) (P 0) := by
    rw [show P 0 = referenceInput ha by simp [P]]
    exact ((reference_agrees ha hn).1.differentiableAt one_ne_zero).hasFDerivAt
  have hd := (outputMap h).hasFDerivAt.comp_hasDerivAt 0 (hf.comp_hasDerivAt 0 hp)
  rw [gravityMap_apply]
  refine mirror_deriv h hd ?_
  have hv : Continuous (vectorValue h V) :=
    (shape_c1 (lift_shape ha (V,diskDensity ha))).continuous
  obtain ⟨K,hz⟩ := vector_lip ha V
  have hs : ∀ᶠ t : ℝ in 𝓝 0, |t| * K < 1/2 :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp)
  filter_upwards [hs,along_shape ha hn V] with t ht hh
  apply mirror_flat (show Continuous (t • vectorValue h V) from continuous_const.smul hv)
    (small_separated hz ht) _ hh
  intro x hx
  simp [hm x hx]

end Dust.Spectral
