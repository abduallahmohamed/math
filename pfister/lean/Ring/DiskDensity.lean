import Ring.DiskParameters
import Ring.ClockSpin

open Dust.Finite Set MeasureTheory
open scoped ContDiff
noncomputable section
namespace Dust.Spectral
variable {r : ℝ}

theorem smooth_disk_weight (h : 1 < r) {w : XY → ℝ} (hw : ContDiff ℝ ∞ w)
    (hs : Function.support w ⊆ closedRegion (3/2)) :
    ∃ y : WeightH h, weightValue h y = w := by
  let f := Complex.ofRealCLM ∘ w ∘ Finite.xy
  have hf : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp (hw.comp Finite.xy.contDiff)
  have hc : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact
      ((compact_closedRegion (3/2)).image Finite.xy.symm.continuous)
    intro p hp
    refine ⟨Finite.xy p,hs ?_,Finite.xy.symm_apply_apply p⟩
    intro hz
    apply hp
    simp [f,hz]
  obtain ⟨a,ha⟩ := smooth_coord h hf hc
  have hr : a ∈ realPlane h := (realPlane_iff h _).mpr (fun p => by rw [ha]; rfl)
  have he (p : XY) : realAt h (Finite.xy.symm p) a = w p := by
    change (sobolevEmbed h a (Finite.xy.symm p)).re = _
    simp [ha,f]
  have hv : (⟨a,hr⟩ : realPlane h) ∈ vanish h (closedRegion (3/2))ᶜ := by
    intro p hp
    exact (he p).trans (Function.notMem_support.mp (fun hm => hp (hs hm)))
  exact ⟨⟨_,hv⟩,funext he⟩

def diskDensity (h : 1 < r) : WeightH h :=
  (smooth_disk_weight h Clock.density_smooth Clock.density_support).choose

theorem diskDensity_eq (h : 1 < r) : weightValue h (diskDensity h) = Clock.density :=
  (smooth_disk_weight h Clock.density_smooth Clock.density_support).choose_spec

theorem diskDensity_mass (h : 1 < r) : ∫ x, weightValue h (diskDensity h) x = 1 := by
  rw [diskDensity_eq,Clock.density_mass]
end Dust.Spectral
