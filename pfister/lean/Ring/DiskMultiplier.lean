import Ring.DiskTurn
import Ring.DiskDensity
import Ring.Cutoff

noncomputable section
open Dust.Finite
open scoped ContDiff
namespace Dust.Spectral
variable {a : ℝ}
set_option maxHeartbeats 900000

/-- Cutting off away from the disk realizes any smooth function on it. -/
theorem smooth_disk (h : 1 < a) {f : XY → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∃ v : DiskH h, ∀ x ∈ closedRegion 2, diskValue h v x = f x := by
  let g := Complex.ofRealCLM ∘ (diskCutoff * f) ∘ Finite.xy
  have hg : ContDiff ℝ ∞ g :=
    Complex.ofRealCLM.contDiff.comp ((diskCutoff_smooth.mul hf).comp Finite.xy.contDiff)
  have hc : HasCompactSupport g := by
    apply HasCompactSupport.of_support_subset_isCompact
      ((compact_closedRegion 3).image Finite.xy.symm.continuous)
    intro p hp
    refine ⟨Finite.xy p,?_,Finite.xy.symm_apply_apply p⟩
    change (Finite.xy p).1^2 + (Finite.xy p).2^2 ≤ (3:ℝ)^2
    by_contra! hn
    have hz := diskCutoff_zero (p := Finite.xy p) (by linarith)
    exact hp (by simp [g,hz])
  obtain ⟨u,hu⟩ := smooth_coord h hg hc
  have hr : u ∈ realPlane h := (realPlane_iff h _).mpr (fun p => by rw [hu]; rfl)
  refine ⟨restrictH h u,fun x hx => ?_⟩
  rw [restrict_value h hr hx]
  change (sobolevEmbed h u (Finite.xy.symm x)).re = _
  have ho : diskCutoff x = 1 := by
    apply diskCutoff_one
    change x.1^2+x.2^2 ≤ (2:ℝ)^2 at hx
    linarith
  simp [hu,g,ho]

def diskMul (h : 1 < a) (v : DiskH h) : DiskH h →L[ℝ] DiskH h :=
  (restrictH h).comp ((strongMul h (extendH h v)).comp (extendH h))

theorem diskMul_apply (h : 1 < a) (v u : DiskH h) (x : XY) (hx : x ∈ closedRegion 2) :
    diskValue h (diskMul h v u) x = diskValue h v x * diskValue h u x := by
  have hv (p : Plane) : (sobolevEmbed h (extendH h v) p).im = 0 := v.val.property p
  have hu (p : Plane) : (sobolevEmbed h (extendH h u) p).im = 0 := u.val.property p
  have hr : strongMul h (extendH h v) (extendH h u) ∈ realPlane h := by
    intro p
    simp [strongMul_apply,Complex.mul_im,hv,hu]
  change diskValue h (restrictH h (strongMul h (extendH h v) (extendH h u))) x = _
  rw [restrict_value h hr hx]
  change (sobolevEmbed h (strongMul h (extendH h v) (extendH h u)) (Finite.xy.symm x)).re = _
  rw [strongMul_apply,Complex.mul_re,hv,zero_mul,sub_zero]
  rfl

end Dust.Spectral
