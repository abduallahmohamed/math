import Ring.ParamRadial
import Ring.ParamCartesian
noncomputable section
open Dust.Finite Dust.Clock Set Filter Topology Real
open scoped ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
variable {u : XY → XY} {F : ℝ → OrbitState → OrbitState}

theorem OrbitEquation.joint (h : OrbitEquation u F) (ha : SmoothArcs u)
    {J : ArcPath →L[ℝ] ArcPath}
    (hj : ∀ (f : ArcPath) (s : ArcTime), (J f) s = ∫ v in (0:ℝ)..s.val, pathExtend f v)
    (r : CollarRadius) (θ : ℝ) (hθ : θ ∈ Icc (-π) π) :
    ∃ ψ : ℝ × ℝ → ArcPath, (∀ᶠ p in 𝓝 (r.val,(0:ℝ)), ContDiffAt ℝ ∞ ψ p) ∧
      ∀ᶠ p in 𝓝 (r.val,(0:ℝ)), p.1 ∈ Icc (7/4:ℝ) 2 →
        ∀ s : ArcTime, ψ p s = fullState u p.1 (θ + p.2*s.val) := by
  obtain ⟨X,hx,hxq⟩ := ha.seed h.regular h.mirror r θ hθ
  have h0 := hxq.self_of_nhdsWithin r.property
  obtain ⟨U,ho,hf,hu⟩ := h.domain
  have hc (s : ArcTime) : (r.val,ContinuousMap.const ArcTime (X r.val) s) ∈ U := by
    rw [h0]
    exact hu r θ
  obtain ⟨G,hg,hv,_⟩ := param_compose ho hf hc
  obtain ⟨ψ,hs,hi⟩ := arc_flow J G X r hx hg
  obtain ⟨W,hw,hwv⟩ := arc_window h.regular θ
  have hw0 : W (r.val,0) = ContinuousMap.const ArcTime (X r.val) := by
    apply ContinuousMap.ext
    intro s
    simp [hwv,h0]
  rw [← hw0] at hi hv
  have hx' := eventually_nhdsWithin_iff.mp hxq
  refine ⟨ψ,hs,?_⟩
  filter_upwards [((continuous_id.prodMk hw).tendsto (r.val,0)).eventually hi,
    ((continuous_fst.prodMk hw).tendsto (r.val,0)).eventually hv,
    (continuous_fst.tendsto (r.val,(0:ℝ))).eventually hx'] with p hp hvp hxp
  intro hpr
  have heq : ψ p = W p := by
    apply hp.mp
    change W p = ContinuousMap.const ArcTime (X p.1) + p.2 • J (G p.1 (W p))
    rw [hxp hpr]
    refine arc_step hj (fullState u p.1) (fun v => F p.1 (fullState u p.1 v))
      (h.deriv ⟨p.1,hpr⟩) θ p.2 _ _ (hwv p) ?_
    intro s
    exact (hvp s).trans (congrArg (F p.1) (hwv p s))
  rw [heq]
  exact hwv p

theorem orbit_extension :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u F, OrbitEquation u F → OrbitBound δ u F →
      ∃ Y : XY → XY, ContDiff ℝ ∞ Y ∧ EqOn Y (deform u) outerDisk := by
  obtain ⟨J,hj,δ,hd,hs⟩ := arc_stable
  exact ⟨δ,hd,fun _ _ h hb => param_cartesian (h.joint (h.radial hb hj hs) hj)⟩

end Dust.Spectral
