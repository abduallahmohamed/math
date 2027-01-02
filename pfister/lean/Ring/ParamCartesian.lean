import Ring.ArcCartesian
import Ring.ArcPatch
noncomputable section
open Dust.Finite Dust.Clock Set Filter Topology Real
open scoped ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096


/-- Patch local smooth orbit families into a global Cartesian extension
agreeing with the deformation on the entire closed collar. -/
theorem param_cartesian {u : XY → XY}
    (h : ∀ (r : CollarRadius) (θ : ℝ), θ ∈ Icc (-π) π →
      ∃ ψ : ℝ × ℝ → ArcPath, (∀ᶠ p in 𝓝 (r.val,(0:ℝ)), ContDiffAt ℝ ∞ ψ p) ∧
        ∀ᶠ p in 𝓝 (r.val,(0:ℝ)), p.1 ∈ Icc (7/4:ℝ) 2 →
          ∀ s : ArcTime, ψ p s = fullState u p.1 (θ + p.2*s.val)) :
    ∃ Y : XY → XY, ContDiff ℝ ∞ Y ∧ EqOn Y (deform u) outerDisk := by
  apply arc_patch (isClosed_Icc.preimage rad_cont)
  intro x hx
  have hr : rad x ∈ Icc (7/4:ℝ) 2 := hx
  obtain ⟨θ,hθ,a,ha,hp⟩ := arc_polar x (by linarith [hr.1])
  obtain ⟨ψ,hs,hψ⟩ := h ⟨rad x,hr⟩ θ hθ
  let P := fun y : XY => (rad y,(a y - θ)/π)
  have hd : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ P y := by
    filter_upwards [hp] with y hy
    exact hy.2.1.prodMk ((hy.1.sub contDiffAt_const).div_const π)
  have ht : Tendsto P (𝓝 x) (𝓝 (rad x,(0:ℝ))) := by
    simpa [P,ha] using hd.self_of_nhds.continuousAt.tendsto
  refine ⟨fun y => (ψ (P y) arcEnd).1,?_,?_⟩
  · filter_upwards [hd,ht.eventually hs] with y hy hy'
    exact ((ContinuousMap.evalCLM ℝ (M := OrbitState) arcEnd).contDiff.contDiffAt.comp y
      (hy'.comp y hy)).fst
  · apply eventually_nhdsWithin_iff.mpr
    filter_upwards [hp,ht.eventually hψ] with y hy hy'
    intro hr'
    rw [hy' hr']
    change deform u (turnXY (θ + (a y - θ)/π*π) (rad y,0)) = _
    rw [div_mul_cancel₀ _ pi_pos.ne',add_sub_cancel,hy.2.2]
end Dust.Spectral
