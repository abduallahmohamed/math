import Ring.ActualBand
import Ring.EmbedC1
import Ring.ShapeBounds

noncomputable section
open Dust.Finite Filter Topology
namespace Dust.Spectral
variable {r : ℝ}
set_option maxHeartbeats 1200000

theorem shape_c1 {hr : 1 < r-1} {x : Pair} {u : XY → XY} (hx : ShapeRep hr u x) :
    ContDiff ℝ 1 u := by
  have h (a : Coeff) : ContDiff ℝ 1 (fun p : XY =>
      (sobolevEmbed (show 1 < r by linarith) a (xy.symm p)).re) :=
    Complex.reCLM.contDiff.comp ((embed_c1 hr a).comp xy.symm.contDiff)
  convert (h x.1).prodMk (h x.2) using 1
  funext p
  obtain ⟨p,rfl⟩ := xy.surjective p
  simp [(hx p).1,(hx p).2]

theorem trim_small (hr : 1 < r-1) {δ : ℝ} (hd : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ {x : Pair} {u : XY → XY} {s : Set XY},
      ShapeRep hr u x → ‖x‖ < η → s ⊆ closedRegion (3/2) →
      ‖trimOp (show 1 < r by linarith) x‖ < δ ∧
      (∀ p ∈ s, deform (trim u) p ∈ closedRegion 2) ∧
      ∃ k : NNReal, (k:ℝ) < δ ∧ LocalChart (trim u) k s := by
  let d := min (δ/2) (1/4)
  have hd' : 0 < d := by unfold d; positivity
  have hd1 : d ≤ 1/4 := min_le_right _ _
  have hd2 : d < δ := (min_le_left _ _).trans_lt (by linarith : δ/2 < δ)
  obtain ⟨b,hb,hB⟩ := shape_bounds hr d hd'
  let T := trimOp (show 1 < r by linarith)
  have he : ∀ᶠ x in 𝓝 (0 : Pair), ‖T x‖ < min b δ :=
    T.continuous.continuousAt.norm.eventually (gt_mem_nhds (by simpa using lt_min hb hd : ‖T 0‖ < min b δ))
  obtain ⟨η,hη,hT⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨η,hη,?_⟩
  intro x u s hx hs hi
  obtain ⟨ht,ht'⟩ := lt_min_iff.mp (hT (y := x) (by rwa [dist_zero_right]))
  have hc := shape_c1 (trim_rep hx)
  have hp := hB (trim_rep hx) hc ht
  refine ⟨ht',fun p h => displaced_source (hi h) ((hp p).1.trans hd1),
    ⟨d,hd'.le⟩,hd2,⟨⟨hc,?_,fun p => (hp p).2⟩,fun p _ => (hp p).1.trans ?_,?_⟩⟩
  · exact NNReal.coe_lt_coe.mp (by change d < (1:NNReal); simp; linarith)
  · linarith
  · intro p h
    have hu : p.1^2+p.2^2 ≤ (3/2)^2 := hi h
    linarith

end Dust.Spectral
