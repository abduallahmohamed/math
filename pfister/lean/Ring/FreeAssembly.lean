import Ring.FreeTubeInputs
import Ring.TubeField

noncomputable section
open Dust.Finite Filter Topology
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 600000

variable {s r ε d : ℝ} {hs : 3/2 < s-1} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {u : E → Motion hs} {W : E → XY → XY} {b : E → SourceArray hs r}
  {bb : 1 < d-1} {Q : E → FreeArgs bb}

/-- The radius, Jacobian and metric trace are unchanged when the two velocity
coordinates are supplied independently of the chart. -/
theorem free_tube_inputs (hr : 4 ≤ r) (he : ε ∈ Set.Ioc (0:ℝ) (1/24))
    (hy : BaselineChart (W x)) (hu : LocalMotion hs r x u) (hw : TubeLabels hs x u ε W)
    (hb : ContDiffAt ℝ ∞ b x) (ht : MeridianTrace hs ε (W x))
    (hg : LabelGeometry hs r x ε W)
    (hv₁ : LabelPatch hs r x ε (W x) (fun y p => (freeVelocity bb (Q y) p).1))
    (hv₂ : LabelPatch hs r x ε (W x) (fun y p => (freeVelocity bb (Q y) p).2)) :
    FreeTubeInputs hs r x u ε W bb Q b := by
  obtain ⟨R,J,_,H,hM,hA⟩ := tube_inputs hr he hy hu hw hb ht hg
  obtain ⟨X,hX,hx⟩ := hv₁
  obtain ⟨Y,hY,hy'⟩ := hv₂
  refine ⟨R,J,fun y p => (X y p,Y y p),H,
    ⟨hM.radius,hM.area,hX,hY,hM.metric,hM.positive,hM.regular,hM.radiusInv,hM.areaInv⟩,?_⟩
  filter_upwards [hA,hx,hy'] with y hm h₁ h₂
  intro p _ hp
  obtain ⟨hR,hJ,_,hH⟩ := hm p hp
  exact ⟨hR,hJ,Prod.ext (h₁ p hp) (h₂ p hp),hH⟩

/-- The trial source is the second component of the enlarged parameter. The
velocity and density labels depend only on its first component. -/
theorem free_trial_tube_patch {δ t : E → ℝ} (hr : 8 ≤ r) (he : ε ∈ Set.Ioc (0:ℝ) (1/24))
    (hy : BaselineChart (W x)) (hu : LocalMotion hs r x u) (hw : TubeLabels hs x u ε W)
    (hd : ContDiffAt ℝ ∞ δ x) (h0 : δ x = 0)
    (hl : ContDiffAt ℝ ∞ (fun y => Real.sqrt (t y / ε)) x)
    (ht : MeridianTrace hs ε (W x)) (hg : LabelGeometry hs r x ε W)
    (hv₁ : LabelPatch hs r x ε (W x) (fun y p => (freeVelocity bb (Q y) p).1))
    (hv₂ : LabelPatch hs r x ε (W x) (fun y p => (freeVelocity bb (Q y) p).2))
    (hweight : LabelPatch hs r x ε (W x) (fun y => freeWeight bb (Q y)))
    (a : SourceArray hs r) : FreeTrialPatch hs r x a u δ ε t W bb Q := by
  have hp : Tendsto Prod.fst (𝓝 (x,a)) (𝓝 x) := continuousAt_fst
  have hv : LocalMotion hs r (x,a) (u ∘ Prod.fst) :=
    ⟨hu.1.comp _ contDiffAt_fst,hu.2.1,hp.eventually hu.2.2⟩
  have hw' : TubeLabels hs (x,a) (u ∘ Prod.fst) ε (W ∘ Prod.fst) := hp.eventually hw
  have hg' : LabelGeometry hs r (x,a) ε (W ∘ Prod.fst) :=
    ⟨hg.radius.fst a,hg.area.fst a,hg.v₁.fst a,hg.v₂.fst a⟩
  have hi : FreeTubeInputs hs r (x,a) (u ∘ Prod.fst) ε (W ∘ Prod.fst) bb
      (Q ∘ Prod.fst) Prod.snd :=
    free_tube_inputs (Q := Q ∘ Prod.fst) (by linarith) he hy hv hw' contDiffAt_snd ht hg'
      (hv₁.fst a) (hv₂.fst a)
  exact free_tube_matter (δ := δ ∘ Prod.fst) (t := t ∘ Prod.fst)
    hr he hy hv hw' contDiffAt_snd (hd.comp _ contDiffAt_fst) h0
    (hl.comp (f := Prod.fst) (x,a) contDiffAt_fst) (hweight.fst a) hi

end Dust.Spectral.Spatial
