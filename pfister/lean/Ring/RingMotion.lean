import Ring.CubicSpin
import Ring.JetSlice
import Ring.ResidualRange
noncomputable section
open Dust.Finite Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral
variable {a : ℝ} {n : ℕ}
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

def spinOutput (h : 1 < a) : DiskVector h →L[ℝ] DiskOutput h :=
  ContinuousLinearMap.id ℝ (DiskVector h)

def ringMotion (b : 1 < a-1) (hn : a ≤ 2*n) :
    let h : 1 < a := by linarith
    ℝ × (motionGraph h × ℝ) → DiskOutput h × ℝ :=
  let h : 1 < a := by linarith
  let ref := restrictedFlat b hn (referenceCap b) (referenceInput b)
  fun q => (accelPart h q.2 - ref - spinOutput h (cubicSpin h q),
    centerMap h (positionPart h q.2))

theorem ringMotion_smooth (b : 1 < a-1) (hn : a ≤ 2*n) :
    ContDiffAt ℝ ∞ (ringMotion b hn) (0,0) := by
  let h : 1 < a := by linarith
  exact ((((accelPart h).contDiff.comp contDiff_snd).contDiffAt.sub contDiffAt_const).sub
    ((spinOutput h).contDiff.contDiffAt.comp _ (cubicSpin_smooth h))).prodMk
    (((centerMap h).contDiff.comp ((positionPart h).contDiff.comp contDiff_snd)).contDiffAt)

lemma norm_near_zero {E F : Type} [TopologicalSpace E] [NormedAddCommGroup F]
    (f : E → F) (hf : Continuous f) (x : E) (hx : f x = 0) :
    ∀ᶠ y in 𝓝 x, ‖f y‖ < 1 :=
  (isOpen_lt hf.norm continuous_const).mem_nhds (by simp [hx])

theorem spin_small (h : 1 < a) :
    ∃ s ∈ 𝓝 (0 : motionGraph h × ℝ), ∀ᶠ e in 𝓝[>] (0:ℝ),
      ∀ z ∈ s, ‖diskMul h (radiusShift h (e,z))‖ < 1 := by
  have hc : ContDiff ℝ ∞ (diskMul h) := by
    unfold diskMul
    exact contDiff_const.clm_comp (((strongMul h).contDiff.comp
      (extendH h).contDiff).clm_comp contDiff_const)
  have hh : ∀ᶠ q in 𝓝 ((0:ℝ),(0 : motionGraph h × ℝ)),
      ‖diskMul h (radiusShift h q)‖ < 1 :=
    norm_near_zero (diskMul h ∘ radiusShift h) (hc.comp (radiusShift_smooth h)).continuous
      (0,0) (by simp [radiusShift,diskMul])
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp hh
  refine ⟨V,hV,?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds hU] with e he
  exact fun z hz => hUV (show (e,z) ∈ U ×ˢ V from ⟨he,hz⟩)

end Dust.Spectral
