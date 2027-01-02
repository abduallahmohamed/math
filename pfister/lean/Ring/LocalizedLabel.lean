import Ring.LocalChart

noncomputable section
open MeasureTheory Real Set
namespace Dust.Finite

variable {u : XY → XY} {k : NNReal} {s : Set XY} {ψ F G : XY → ℝ}

def cutPair (u : XY → XY) (F G ψ : XY → ℝ) :=
  labelPair (deform u) (undo u) ((diskCutoff ∘ undo u) * F) ((diskCutoff ∘ undo u) * G) ψ

def bandPair (u : XY → XY) (F G ψ : XY → ℝ) :=
  labelPair (deform u) (undo u) ((ψ ∘ undo u) * F) ((ψ ∘ undo u) * G) diskCutoff

def cutSystem (u : XY → XY) (ε : ℝ) (F G ψ : XY → ℝ) (b : ℝ) : Prop :=
  cutPair u (liftRadius ε F) (liftRadius ε G) ψ =
    b - bandPair u (liftRadius ε F) (liftRadius ε G) ψ ∧
  cutPair u G (-F) ψ = 0 - bandPair u G (-F) ψ

theorem LocalChart.cut_pair (h : LocalChart u k s)
    {J : (XY → ℝ) → ℝ} (hw : WeakPair 4 F G J)
    (hf : IntegrableOn F (closedRegion 4)) (hg : IntegrableOn G (closedRegion 4))
    (hψ : ContDiff ℝ 1 ψ) :
    cutPair u F G ψ =
      J ((diskCutoff ∘ undo u) * (ψ ∘ undo u)) - bandPair u F G ψ := by
  have hc : ContDiff ℝ 1 diskCutoff := diskCutoff_smooth.of_le (by simp)
  have he := hw.localize hf hg (hc.comp h.backward) (hψ.comp h.backward) h.cutoff_zero
  unfold cutPair bandPair labelPair
  rw [← pullback_global h.left h.right h.forward h.backward hψ,
    ← pullback_global h.left h.right h.forward h.backward hc]
  convert he using 2
  congr 1
  apply integral_congr_ae
  filter_upwards with q
  simp only [gradientPair,Pi.mul_apply]
  ring

theorem LocalChart.cut_system (h : LocalChart u k s)
    {J : (XY → ℝ) → ℝ} {ε : ℝ} (hw : equations 4 ε F G J)
    (hψ : ContDiff ℝ 1 ψ) :
    cutSystem u ε F G ψ (J ((diskCutoff ∘ undo u) * (ψ ∘ undo u))) :=
  ⟨h.cut_pair hw.2.2.1 (integrableOn_liftRadius _ hw.1)
    (integrableOn_liftRadius _ hw.2.1) hψ,
   h.cut_pair hw.2.2.2 hw.2.1 hw.1.neg hψ⟩

/-- Both label equations, including cutoff corrections, for every global C¹ test. -/
theorem localized_equations {w : XY → ℝ} {ε : ℝ}
    (h : LocalChart u k s) (hs : MeasurableSet s) (hw : Measurable w)
    (hp : ∀ i ∈ s, 0 ≤ w i) (hint : IntegrableOn w s)
    (he : 0 < ε) (he' : ε ≤ 1/24) (hψ : ContDiff ℝ 1 ψ) :
    let E := physical (labelMass s w) (fun i : s => deform u i)
    let b := -(2*π*∫ i in s, w i * ψ i)
    cutSystem u ε (E (radialPart ε 1 0)) (E (radialPart ε 0 1)) ψ b ∧
    cutSystem u 0 (E (fun _ => flatX)) (E (fun _ => flatZ)) ψ b := by
  have := label_finite hs hint
  obtain ⟨v,z⟩ := physical_poisson (μ := labelMass s w) (by norm_num : (0:ℝ) < 4)
    he (by linarith) (h.forward.continuous.measurable.comp measurable_subtypeVal)
    (fun i => h.image_source i i.property)
  have hj : (∫ i : s, ((diskCutoff ∘ undo u) * (ψ ∘ undo u)) (deform u i)
      ∂labelMass s w) = ∫ i in s, w i * ψ i := by
    rw [← label_integral hs hw hp ψ]
    apply integral_congr_ae
    filter_upwards with i
    simp only [Pi.mul_apply,Function.comp_apply,h.left _,diskCutoff_one (h.inside i i.property),one_mul]
  dsimp only
  rw [← hj]
  exact ⟨h.cut_system v hψ,h.cut_system z hψ⟩

end Dust.Finite
#print axioms Dust.Finite.localized_equations
