import Ring.ArcExtend
noncomputable section
open Dust.Finite Dust.Clock Set Filter Topology
open scoped ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

/-- The same finite-thickness root has an extension in the whole-plane
motion space, smooth outside the inner collar radius. -/
theorem extended_branch :
    let h : 1 < ((6:ℕ):ℝ) := by norm_num
    let b : 1 < ((6:ℕ):ℝ)-1 := by norm_num
    ∀ W ∈ 𝓝 (0 : motionGraph h × ℝ), ∀ᶠ e in 𝓝[>] (0:ℝ),
      ∃ he : e ∈ Ioc (0:ℝ) (1/24), ∃ z ∈ W,
        RegularRoot (n:=3) b (by norm_num) ⟨e,he⟩ z ∧
        ∃ U, ExtendedMotion h (vectorValue h (positionPart h z)) U := by
  intro h b W hW
  obtain ⟨J,hj,hr⟩ := radial_branch
  filter_upwards [hr W hW] with e hw
  obtain ⟨he,z,hz,hroot,ha⟩ := hw
  have hm : Reflection h (positionPart h z) := z.1.property.1
  obtain ⟨Y,hy,heq⟩ := ha.cartesian hj hroot.2.1 he (vector_finite h 2 (by norm_num) _) hm
  exact ⟨he,z,hz,hroot,extend_motion h (by norm_num) z.1 hy heq⟩

theorem extended_newtonian :
    let h : 1 < ((6:ℕ):ℝ) := by norm_num
    ∃ (e t : ℝ) (u U : XY → XY), 0 < e ∧ e < 1/24 ∧ 0 < t ∧
      NewtonBalance e u t ∧ PointBalance e u t ∧ ExtendedMotion h u U := by
  intro h
  obtain ⟨e,hs,he⟩ := ((extended_branch univ univ_mem).and
    (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1/24)) :
      ∀ᶠ e in 𝓝[>] (0:ℝ), e < 1/24)).exists
  obtain ⟨hi,z,_,hw,U,hu⟩ := hs
  exact ⟨e,z.2,_,U,hi.1,he,hw.2.2.1,hw.2.1,
    RegularRoot.point (a:=((6:ℕ):ℝ)) (n:=3) (by norm_num) (by norm_num) ⟨e,hi⟩ z hw,hu⟩
end Dust.Spectral
