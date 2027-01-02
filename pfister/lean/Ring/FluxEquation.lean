import Ring.Flux

noncomputable section
open MeasureTheory Real Set
namespace Dust.Finite

variable {u : XY → XY} {s : Set XY} {k : NNReal} {F G ψ w : XY → ℝ} {ε : ℝ}

def flatTest (u : XY → XY) (F G ψ : XY → ℝ) :=
  ∫ p, gradientPair (localized u F) (localized u G) ψ p

def fluxEquation (u : XY → XY) (s : Set XY) (w : XY → ℝ) (ε : ℝ) (F G ψ : XY → ℝ) : Prop :=
  flatTest u F G ψ = correction u F G ψ +
    (-(2*π*∫ i in s, w i * (ψ i / radialWeight ε (deform u i))) +
    labelDrift u ε F ψ - bandPair u F G ψ) ∧
  flatTest u G (-F) ψ = correction u G (-F) ψ - bandPair u G (-F) ψ

theorem LocalChart.flux_equation (h : LocalChart u k s) (hψ : ContDiff ℝ 1 ψ)
    (hf : IntegrableOn F (closedRegion 4)) (hg : IntegrableOn G (closedRegion 4))
    (he : labelPDE u s w ε F G ψ) : fluxEquation u s w ε F G ψ := by
  unfold fluxEquation flatTest
  rw [h.split_flux hf hg hψ,h.split_flux hg hf.neg hψ,he.1,he.2,sub_eq_add_neg]
  simp [sub_eq_add_neg]

theorem signed_flux (h : LocalChart u k s) (hs : MeasurableSet s)
    (hw : Measurable w) (hint : IntegrableOn w s)
    (he : 0 < ε) (he' : ε ≤ 1/24) (hψ : ContDiff ℝ 1 ψ) :
    let E := signedField u s w
    fluxEquation u s w ε (E (radialPart ε 1 0)) (E (radialPart ε 0 1)) ψ ∧
    fluxEquation u s w 0 (E (fun _ => flatX)) (E (fun _ => flatZ)) ψ := by
  obtain ⟨v,z⟩ := h.signed_equations hs hw hint he he'
  obtain ⟨a,b⟩ := signed_label_pde h hs hw hint he he' hψ
  exact ⟨h.flux_equation hψ v.1 v.2.1 a, h.flux_equation hψ z.1 z.2.1 b⟩
end Dust.Finite
#print axioms Dust.Finite.signed_flux
