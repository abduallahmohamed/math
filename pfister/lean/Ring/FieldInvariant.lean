import Ring.SmoothClosedRange
import Ring.Inversion

noncomputable section
open Filter Topology
open scoped ContDiff
namespace Dust.Spectral.Spatial
variable {P B : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

theorem field_invariant {F : P × B → B} {p : P} {b : B}
    (hd : ContDiffAt ℝ ∞ F (p,b)) (hs : ∀ᶠ y in 𝓝 b, F (p,y) = y - b)
    (M : Submodule ℝ B) (hc : IsClosed (M : Set B))
    (hm : ∀ᶠ z in 𝓝 (p,b), z.2 - b ∈ M → F z ∈ M) :
    ∀ᶠ z in 𝓝 (p,b), F z = 0 → z.2 - b ∈ M := by
  classical
  let : CompleteSpace M := hc.completeSpace_coe
  let J : P × M → P × B := fun z => (z.1,(z.2 : B) + b)
  have hj : J (p,0) = (p,b) := by simp [J]
  have hJ : ContDiff ℝ ∞ J :=
    contDiff_fst.prodMk ((M.subtypeL.contDiff.comp contDiff_snd).add contDiff_const)
  have ht : Tendsto J (𝓝 (p,0)) (𝓝 (p,b)) := hj ▸ hJ.continuous.continuousAt
  let G : P × M → M := fun z => if h : F (J z) ∈ M then ⟨F (J z),h⟩ else 0
  have he : ∀ᶠ z in 𝓝 (p,(0:M)), (G z : B) = F (J z) := by
    filter_upwards [ht.eventually hm] with z hz
    have h := hz (by simp [J])
    simp [G,h]
  have hg : ContDiffAt ℝ ∞ G (p,0) := by
    apply smooth_closed_range M.subtypeₗᵢ
    exact ((show ContDiffAt ℝ ∞ F (J (p,0)) by rwa [hj]).comp _ hJ.contDiffAt).congr_of_eventuallyEq he
  have hslice : ∀ᶠ y in 𝓝 (0:M), G (p,y) = y - 0 := by
    have h : Tendsto (fun y : M => (p,y)) (𝓝 0) (𝓝 (p,0)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [h.eventually he,((show Tendsto Prod.snd (𝓝 (p,b)) (𝓝 b) from continuousAt_snd).comp (ht.comp h)).eventually hs] with y hy hy'
    apply Subtype.ext
    exact hy.trans (hy'.trans (by simp [J]))
  obtain ⟨ψ,hψ,hcψ,hzero,_⟩ := Inversion.field_branch hg hslice
  obtain ⟨φ,_,_,_,hu⟩ := Inversion.field_branch hd hs
  have hpath : Tendsto (fun q => (q,ψ q)) (𝓝 p) (𝓝 (p,0)) := by
    rw [← hψ]
    exact tendsto_id.prodMk_nhds hcψ.continuousAt
  have hφ : ∀ᶠ q in 𝓝 p, φ q - b ∈ M := by
    filter_upwards [hpath.eventually he,(ht.comp hpath).eventually hu,hzero] with q h1 h2 h3
    have h4 : F (J (q,ψ q)) = 0 := h1.symm.trans (by rw [h3]; rfl)
    have h5 : φ q = (ψ q : B) + b := h2.mp h4
    rw [h5,add_sub_cancel_right]
    exact (ψ q).property
  filter_upwards [hu,(show Tendsto Prod.fst (𝓝 (p,b)) (𝓝 p) from continuousAt_fst).eventually hφ]
    with z hz h
  intro h0
  rw [← hz.mp h0]
  exact h

end Dust.Spectral.Spatial
