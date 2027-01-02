import Ring.FiniteFourier
import Ring.DiskMultiplier
import Ring.DiskClosed

noncomputable section
open Dust.Finite
open scoped ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 900000

/-- Cutting off away from the disk realizes a finite-order function on it. -/
theorem finite_disk_scalar {s : ℕ} (h : 1 < (s:ℝ)) {f : XY → ℝ} (hf : ContDiff ℝ s f) :
    ∃ v : DiskH h, ∀ x ∈ closedRegion 2, diskValue h v x = f x := by
  let g := Complex.ofRealCLM ∘ (diskCutoff * f) ∘ Finite.xy
  have hg : ContDiff ℝ s g :=
    Complex.ofRealCLM.contDiff.comp (((diskCutoff_smooth.of_le (by simp)).mul hf).comp Finite.xy.contDiff)
  have hc : HasCompactSupport g := by
    apply HasCompactSupport.of_support_subset_isCompact
      ((compact_closedRegion 3).image Finite.xy.symm.continuous)
    intro p hp
    refine ⟨Finite.xy p,?_,Finite.xy.symm_apply_apply p⟩
    change (Finite.xy p).1^2 + (Finite.xy p).2^2 ≤ (3:ℝ)^2
    by_contra! hn
    have hz := diskCutoff_zero (p := Finite.xy p) (by linarith)
    exact hp (by simp [g,hz])
  obtain ⟨u,hu⟩ := finite_coord h hg hc
  have hr : u ∈ realPlane h := (realPlane_iff h _).mpr (fun p => by rw [hu]; rfl)
  refine ⟨restrictH h u,fun x hx => ?_⟩
  rw [restrict_value h hr hx]
  change (sobolevEmbed h u (Finite.xy.symm x)).re = _
  have ho : diskCutoff x = 1 := by
    apply diskCutoff_one
    change x.1^2+x.2^2 ≤ (2:ℝ)^2 at hx
    linarith
  simp [hu,g,ho]

theorem finite_disk {s : ℕ} (hs : 1 < (s:ℝ)) {f : XY → XY} (hf : ContDiff ℝ s f) :
    ∃ V : DiskVector hs, ∀ x ∈ closedRegion 2, vectorValue hs V x = f x := by
  obtain ⟨u,hu⟩ := finite_disk_scalar hs hf.fst
  obtain ⟨v,hv⟩ := finite_disk_scalar hs hf.snd
  exact ⟨(u,v),fun x hx => Prod.ext (hu x hx) (hv x hx)⟩

end Dust.Spectral
