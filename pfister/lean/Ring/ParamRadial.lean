import Ring.ParamOrbit
import Ring.ParamImplicit
import Ring.ParamCompose
noncomputable section
open Dust.Finite Dust.Clock Set Filter Topology Real
open scoped ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
variable {u : XY → XY} {F : ℝ → OrbitState → OrbitState}

def SmoothArcs (u : XY → XY) : Prop :=
  ∀ r : CollarRadius, ∃ ψ : ℝ → ArcData,
    (∀ᶠ q in 𝓝[Icc (7/4:ℝ) 2] r.val, ∀ s, (ψ q).1 s = arcOrbit u q s) ∧
    ∀ᶠ q in 𝓝 r.val, ContDiffAt ℝ ∞ ψ q

theorem OrbitEquation.radial (h : OrbitEquation u F) {δ : ℝ} (hb : OrbitBound δ u F)
    {J : ArcPath →L[ℝ] ArcPath}
    (hj : ∀ (f : ArcPath) (s : ArcTime), (J f) s = ∫ v in (0:ℝ)..s.val, pathExtend f v)
    (hs : ∀ M : ArcPath →L[ℝ] ArcPath,
        (∀ (f : ArcPath) (t : ArcTime),
          ‖M f t - vacuumODE t.val (f t)‖ ≤ δ * ‖f t‖) →
        (arcSystem J M).IsInvertible) : SmoothArcs u := by
  obtain ⟨p,hp,ht⟩ := arc_track h.regular
  obtain ⟨U,ho,hf,hu⟩ := h.domain
  intro r
  have hd (s : ArcTime) : (r.val,(p r.val).1 s) ∈ U := by
    rw [(ht r).1]
    exact hu r s
  obtain ⟨G,hg,hn,hD⟩ := param_compose ho hf hd
  have hi := hs (fderiv ℝ (G r.val) (p r.val).1) (by
    intro v s
    rw [hD,(ht r).1]
    exact hb r s (v s))
  have hz : ∀ᶠ q in 𝓝[Icc (7/4:ℝ) 2] r.val, (p q).1 = arcLaunch (p q).2 +
      J (G q (p q).1) ∧ arcGate (p q).1 = 0 := by
    filter_upwards [self_mem_nhdsWithin,(((continuous_id.prodMk hp.fst).tendsto r.val).eventually hn).filter_mono
      nhdsWithin_le_nhds] with q hq hG
    obtain ⟨f,g,b,h₁,h₂,hx,hy⟩ := h.integral hj ⟨q,hq⟩
    have hfp : f = (p q).1 := ContinuousMap.ext fun s => (h₁ s).trans ((ht q).1 s).symm
    rw [hfp] at hx h₂ hy
    have hbq := (ht q).2 J hj g b hx
    rw [hbq] at hx
    have heq : g = G q (p q).1 := ContinuousMap.ext fun s => (h₂ s).trans (hG s).symm
    exact ⟨heq ▸ hx,hy⟩
  obtain ⟨ψ,ha,hψ⟩ := param_implicit J G r p hp hg hi r.property hz
  refine ⟨ψ,?_,hψ.mono fun _ hq => hq.1⟩
  filter_upwards [ha] with q hq
  rw [hq]
  exact (ht q).1

theorem SmoothArcs.seed (h : SmoothArcs u) (hu : ContDiff ℝ 2 u)
    (hm : ∀ x ∈ closedRegion 2, u (x.1,-x.2) = ((u x).1,-(u x).2))
    (r : CollarRadius) (θ : ℝ) (hθ : θ ∈ Icc (-π) π) :
    ∃ X : ℝ → OrbitState, (∀ᶠ q in 𝓝 r.val, ContDiffAt ℝ ∞ X q) ∧
      ∀ᶠ q in 𝓝[Icc (7/4:ℝ) 2] r.val, X q = fullState u q θ := by
  obtain ⟨ψ,ha,hb⟩ := h r
  let Y := fun (s : ArcTime) (q : ℝ) => (ψ q).1 s
  have hy (s : ArcTime) : ∀ᶠ q in 𝓝 r.val, ContDiffAt ℝ ∞ (Y s) q := by
    filter_upwards [hb] with q hq
    exact (ContinuousMap.evalCLM ℝ (M := OrbitState) s).contDiff.contDiffAt.comp q hq.fst
  by_cases ht : 0 ≤ θ
  · let s : ArcTime := ⟨θ,ht,hθ.2⟩
    refine ⟨Y s,hy s,?_⟩
    filter_upwards [ha] with q hq
    exact hq s
  · let s : ArcTime := ⟨-θ,by linarith,by linarith [hθ.1]⟩
    refine ⟨arcReflect ∘ Y s,?_,?_⟩
    · have hc : ContDiff ℝ ∞ arcReflect := by unfold arcReflect; fun_prop
      filter_upwards [hy s] with q hq
      exact hc.contDiffAt.comp q hq
    · filter_upwards [ha,self_mem_nhdsWithin] with q hq hq'
      have hi : q ∈ Ioc (0:ℝ) 2 := ⟨by linarith [hq'.1],hq'.2⟩
      change arcReflect ((ψ q).1 s) = _
      rw [hq s]
      change arcReflect (fullState u q (-θ)) = _
      rw [← fullState_neg hu hm hi,neg_neg]


end Dust.Spectral
