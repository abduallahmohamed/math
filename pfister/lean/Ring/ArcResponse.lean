import Ring.ArcBranch
import Ring.ArcOpen
import Ring.ArcCompose
noncomputable section
open Dust.Finite Dust.Clock Set Filter Topology
open scoped ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

lemma arc_rhs_deriv {e t : ℝ} {u : XY → XY} (hb : NewtonBalance e u t)
    (he : e ∈ Ioc (0:ℝ) (1/24)) (r : CollarRadius) (s : ArcTime) (v : OrbitState) :
    fderiv ℝ (arcRhs e t r u) (arcOrbit u r s) v =
      (v.2,arcDerivative e t u (r,s) v.1) := by
  obtain ⟨_,hc⟩ := hb.1
  have hd := (collarAccel_smooth hc he (arc_label_mem (r,s)).1
    (arc_label_mem (r,s)).2 t r).differentiableAt (by simp)
  let z := arcOrbit u r s
  have hp := hd.hasFDerivAt.comp z (ContinuousLinearMap.fst ℝ XY XY).hasFDerivAt
  have hj := ((ContinuousLinearMap.snd ℝ XY XY).hasFDerivAt.prodMk hp).fderiv
  exact congrArg (fun A : OrbitState →L[ℝ] OrbitState => A v) hj

theorem ArcRegular.response {J : ArcPath →L[ℝ] ArcPath} {e t : ℝ} {u : XY → XY}
    (h : ArcRegular J e t u) (hb : NewtonBalance e u t)
    (he : e ∈ Ioc (0:ℝ) (1/24)) (r : CollarRadius) {f : ArcPath}
    (hf : ∀ s, f s = arcOrbit u r s) :
    ∃ G : ArcPath → ArcPath, ContDiffAt ℝ ∞ G f ∧ (∀ᶠ w in 𝓝 f, ContDiffAt ℝ ∞ G w) ∧
      (∀ᶠ g in 𝓝 f, ∀ s, G g s = arcRhs e t r u (g s)) ∧
      (arcSystem J (fderiv ℝ G f)).IsInvertible := by
  obtain ⟨_,hc⟩ := hb.1
  obtain ⟨U,ho,hs,hu⟩ := arc_open hc he t (arc_radius r)
  obtain ⟨G,hg,hgn,hv,hd⟩ := arc_compose ho hs (f := f) (fun s => by rw [hf]; exact hu s)
  obtain ⟨_,_,_,M,_,_,_,_,hm,hi⟩ := h r
  have hM : fderiv ℝ G f = M := by
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousMap.ext
    intro s
    rw [hd,hf,hm,arc_rhs_deriv hb he r]
  exact ⟨G,hg,hgn,hv,hM.symm ▸ hi⟩
end Dust.Spectral
