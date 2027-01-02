import Ring.ArcWindow
import Ring.ArcFlow
import Ring.ArcStep
noncomputable section
open Dust.Finite Dust.Clock Set Filter Topology Real
open scoped ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096

/-- A signed angular step gives a common formula across either reflection axis. -/
theorem RadialArcs.joint {J : ArcPath →L[ℝ] ArcPath} {e t : ℝ} {u : XY → XY}
    (h : RadialArcs J e t u)
    (hj : ∀ (f : ArcPath) (s : ArcTime), (J f) s = ∫ v in (0:ℝ)..s.val, pathExtend f v)
    (hb : NewtonBalance e u t) (he : e ∈ Ioc (0:ℝ) (1/24)) (hu : ContDiff ℝ 2 u)
    (hm : ∀ x ∈ closedRegion 2, u (x.1,-x.2) = ((u x).1,-(u x).2))
    (r : CollarRadius) (θ : ℝ) (hθ : θ ∈ Icc (-π) π) :
    ∃ ψ : ℝ × ℝ → ArcPath, (∀ᶠ p in 𝓝 (r.val,(0:ℝ)), ContDiffAt ℝ ∞ ψ p) ∧
      ∀ᶠ p in 𝓝 (r.val,(0:ℝ)), p.1 ∈ Icc (7/4:ℝ) 2 →
        ∀ s : ArcTime, ψ p s = fullState u p.1 (θ + p.2*s.val) := by
  obtain ⟨X,hx,ha⟩ := h.seed hu hm r θ hθ
  have h0 := ha.self_of_nhdsWithin r.property
  obtain ⟨G,hg,hv⟩ := arc_window_rhs hb he r θ
  rw [← h0] at hg hv
  obtain ⟨ψ,hs,hi⟩ := arc_flow J G X r hx hg
  obtain ⟨W,hw,hwv⟩ := arc_window hu θ
  have hw0 : W (r.val,0) = ContinuousMap.const ArcTime (X r.val) := by
    apply ContinuousMap.ext
    intro s
    simp [hwv,h0]
  rw [← hw0] at hi hv
  have hx' := eventually_nhdsWithin_iff.mp ha
  refine ⟨ψ,hs,?_⟩
  filter_upwards [((continuous_id.prodMk hw).tendsto (r.val,0)).eventually hi,
    (hw.tendsto (r.val,0)).eventually hv,
    (continuous_fst.tendsto (r.val,(0:ℝ))).eventually hx'] with p hp hvp hxp
  intro hpr
  have heq : ψ p = W p := by
    apply hp.mp
    change W p = ContinuousMap.const ArcTime (X p.1) + p.2 • J (G p.1 (W p))
    rw [hxp hpr]
    refine arc_step hj (fullState u p.1) (fun v => arcRhs e t p.1 u (fullState u p.1 v))
      (fullState_deriv hb he hu (arc_radius ⟨p.1,hpr⟩)) θ p.2 _ _ (hwv p) ?_
    intro s
    rw [hvp,hwv]
  rw [heq]
  exact hwv p
end Dust.Spectral
