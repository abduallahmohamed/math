import Ring.TubeAssembly
import Ring.FieldResidual
import Ring.TubeMotion

noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 280000

open Filter Topology
variable {s : ℝ}

open Dust.Finite Dust.Clock
variable {r ε : ℝ} {hs : 3/2 < s-1} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {u : E → Motion hs} {W : E → XY → XY} {b : E → SourceArray hs r}



theorem LabelPatch.fst {Y : XY → XY} {f : E → XY → ℝ}
    (hf : LabelPatch hs r x ε Y f) (a : SourceArray hs r) :
    LabelPatch hs r (x,a) ε Y (f ∘ Prod.fst) := by
  obtain ⟨A,⟨B,hb,hB⟩,ha⟩ := hf
  have ht : Tendsto Prod.fst (𝓝 (x,a)) (𝓝 x) := continuousAt_fst
  exact ⟨A ∘ Prod.fst,⟨B ∘ Prod.fst,hb.comp _ contDiffAt_fst,ht.eventually hB⟩,ht.eventually ha⟩

theorem trial_tube_patch {δ t : E → ℝ} (hr : 8 ≤ r) (he : ε ∈ Set.Ioc (0:ℝ) (1/24))
    (hy : BaselineChart (W x)) (hu : LocalMotion hs r x u) (hw : TubeLabels hs x u ε W)
    (hd : ContDiffAt ℝ ∞ δ x) (h0 : δ x = 0)
    (hl : ContDiffAt ℝ ∞ (fun y => Real.sqrt (t y / ε)) x)
    (ht : MeridianTrace hs ε (W x)) (hg : LabelGeometry hs r x ε W)
    (a : SourceArray hs r) : TrialMatterPatch hs r x a u δ ε t W := by
  have hp : Tendsto Prod.fst (𝓝 (x,a)) (𝓝 x) := continuousAt_fst
  have hv : LocalMotion hs r (x,a) (u ∘ Prod.fst) :=
    ⟨hu.1.comp _ contDiffAt_fst,hu.2.1,hp.eventually hu.2.2⟩

  have hw' : TubeLabels hs (x,a) (u ∘ Prod.fst) ε (W ∘ Prod.fst) := hp.eventually hw
  have hg' : LabelGeometry hs r (x,a) ε (W ∘ Prod.fst) :=
    ⟨hg.radius.fst a,hg.area.fst a,hg.v₁.fst a,hg.v₂.fst a⟩
  apply tube_matter (b := Prod.snd) (δ := δ ∘ Prod.fst) (t := t ∘ Prod.fst)
    hr he hy hv hw' contDiffAt_snd (hd.comp _ contDiffAt_fst) h0 (hl.comp (f := Prod.fst) (x,a) contDiffAt_fst)
  exact tube_inputs (by linarith) he hy hv hw' contDiffAt_snd ht hg'

theorem tube_field_solution [CompleteSpace E] {δ t : E → ℝ}
    (hr : 8 ≤ r) (he : ε ∈ Set.Ioc (0:ℝ) (1/24))
    (hy : BaselineChart (W x)) (hu : LocalMotion hs r x u) (hw : TubeLabels hs x u ε W)
    (hd : ContDiffAt ℝ ∞ δ x) (h0 : δ x = 0)
    (hl : ContDiffAt ℝ ∞ (fun y => Real.sqrt (t y / ε)) x)
    (ht : MeridianTrace hs ε (W x)) (hg : LabelGeometry hs r x ε W)
    {a : SourceArray hs r} (ha : branchMetric hs r 0 a = sourceLimit ε (W x)) :
    ∃ φ : E → SourceArray hs r, φ x = a ∧ ContDiffAt ℝ ∞ φ x ∧
      ∀ᶠ y in 𝓝 x, SourceLaw (δ y) ε (t y) (W y) (branchMetric hs r (u y) (φ y)) :=
  field_solution (by linarith) hu hd h0 he hy ha
    (trial_tube_patch hr he hy hu hw hd h0 hl ht hg a)

end Dust.Spectral.Spatial
