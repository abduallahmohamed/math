import Ring.FlatResidual
import Ring.FlatNeighborhood

noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set
namespace Dust.Spectral
variable {a : ℝ} {n : ℕ}
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 2048

lemma reference_mirror (ha : 1 < a-1) (hn : a ≤ 2*n) :
    let h : 1 < a := by linarith
    diskResult h (restrictedFlat ha hn (referenceCap ha) (referenceInput ha)) ∈ mirrorDisk h := by
  intro h x hx
  rw [reference_force ha hn _ (mirror_mem hx),reference_force ha hn _ hx]
  simp [speedSq,rad]

theorem flatResidual_range (ha : 1 < a-2) (hn : a ≤ 2*n) :
    let h : 1 < a := by linarith
    ∀ᶠ z : motionGraph h × ℝ in 𝓝 0, diskResult h (flatResidual ha hn z).1 ∈ mirrorDisk h := by
  intro h
  let b : 1 < a-1 := by linarith
  have ht : Tendsto (positionPart h) (𝓝 0) (𝓝 0) :=
    by simpa only [map_zero] using ((positionPart h).continuous.tendsto 0)
  filter_upwards [ht.eventually (flat_neighborhood b hn)] with z hz
  have hv : Reflection h (positionPart h z) := z.1.property.1
  exact (mirrorDisk h).sub_mem ((mirrorDisk h).add_mem
    (mirror_clock h z.1.val.2 z.1.property.2.1)
    ((mirrorDisk h).sub_mem (hz.2.2 hv) (reference_mirror b hn)))
    ((mirrorDisk h).smul_mem z.2 (mirror_horizontal h))

end Dust.Spectral
