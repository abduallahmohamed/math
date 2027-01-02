import Ring.ThinResidual
import Ring.MirrorRing
import Ring.RelativePersist
import Ring.FlatStrict
noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set
namespace Dust.Spectral
variable {a : ℝ} {n : ℕ}
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

def mirrorIn (h : 1 < a) : (mirrorDisk h × ℝ) →ₗᵢ[ℝ] (DiskOutput h × ℝ) where
  toFun := forgetMirror h
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

theorem thin_range (b : 1 < a-1) (hn : a ≤ 2*n) :
    let h : 1 < a := by linarith
    ∃ t ∈ 𝓝 (0 : motionGraph h × ℝ), ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ he : e ∈ Ioc (0:ℝ) (1/24),
      ∀ z ∈ t, DifferentiableAt ℝ (thinResidual b hn ⟨e,he⟩) z ∧
        thinResidual b hn ⟨e,he⟩ z ∈ Set.range (mirrorIn h) := by
  intro h
  obtain ⟨s,hs,hg⟩ := gravity_near b hn
  obtain ⟨t,ht,hd⟩ := slice_diff (ringMotion_smooth b hn)
  obtain ⟨u,hu,hv⟩ := spin_small h
  refine ⟨s ∩ t ∩ u,inter_mem (inter_mem hs ht) hu,?_⟩
  filter_upwards [hg,hd,hv] with e he hd' hv'
  intro hi z hz
  obtain ⟨hf,_,hk⟩ := he hi z hz.1.1
  have hm := (hd' hi z hz.1.2).1
  refine ⟨hm.add ((withGravity h).differentiableAt.comp z hf),?_⟩
  have hr : Reflection h (positionPart h z) := z.1.property.1
  have hh : diskResult h (thinResidual b hn ⟨e,hi⟩ z).1 ∈ mirrorDisk h :=
    (mirrorDisk h).add_mem ((mirrorDisk h).sub_mem ((mirrorDisk h).sub_mem
      (mirror_clock h z.1.val.2 z.1.property.2.1) (reference_mirror b hn))
      (cubicSpin_mirror h (e,z) (hv' z hz.2))) (mirror_ring hr hk)
  exact ⟨(⟨_,hh⟩,(thinResidual b hn ⟨e,hi⟩ z).2),rfl⟩

end Dust.Spectral
