import Ring.NearInputs
import Ring.NearFreeRhs
import Ring.NearBranch
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 1200000

open Filter Topology
variable {s : ℝ}

open Dust.Finite Dust.Clock
variable {r ε : ℝ} {hs : 3/2 < s-1} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {u : E → Motion hs} {W : E → XY → XY} {b : E → SourceArray hs r}


variable {d : ℝ} {bb : 1 < d-1} {Q : E → FreeArgs bb}

theorem near_trial_rhs {δ t : E → ℝ} (hr : 8 ≤ r) (he : ε ∈ Set.Ioc (0:ℝ) (1/24))
    (hy : BaselineChart (W x)) (hu : LocalMotion hs r x u) (hw : TubeLabels hs x u ε W)
    (hdu : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ u z)
    (hd : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ δ z) (h0 : δ x = 0)
    (hl : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ (fun y => Real.sqrt (t y / ε)) z)
    (ht : MeridianTrace hs ε (W x))
    (hR₀ : NearLabelPatch hs r x ε (W x) (fun y => radiusAt ε (W y)))
    (hJ₀ : NearLabelPatch hs r x ε (W x) (fun y => areaAt (W y)))
    (h₁ : NearLabelPatch hs r x ε (W x) (fun y p => (freeVelocity bb (Q y) p).1))
    (h₂ : NearLabelPatch hs r x ε (W x) (fun y p => (freeVelocity bb (Q y) p).2))
    (h₃ : NearLabelPatch hs r x ε (W x) (fun y => freeWeight bb (Q y)))
    (a : SourceArray hs r) : FreeNearRhs hs r x a u δ ε t W bb Q := by
  have hp : Tendsto Prod.fst (𝓝 (x,a)) (𝓝 x) := continuousAt_fst
  have hv : LocalMotion hs r (x,a) (u ∘ Prod.fst) :=
    ⟨hu.1.comp _ contDiffAt_fst,hu.2.1,hp.eventually hu.2.2⟩
  have hw' : TubeLabels hs (x,a) (u ∘ Prod.fst) ε (W ∘ Prod.fst) := hp.eventually hw
  have hv' : ∀ᶠ z in 𝓝 (x,a), ContDiffAt ℝ ∞ (u ∘ Prod.fst) z :=
    (hp.eventually hdu).mono fun z hz => hz.comp z contDiffAt_fst
  have hb : ∀ᶠ z in 𝓝 (x,a), ContDiffAt ℝ ∞ Prod.snd z := Eventually.of_forall fun _ => contDiffAt_snd
  have hj := near_branch_patches (by linarith) hv hv' hb
  apply near_free_rhs (by linarith) hu hj hd h0
  have hI : NearTubeInputs hs r (x,a) (u ∘ Prod.fst) ε (W ∘ Prod.fst) bb
      (Q ∘ Prod.fst) Prod.snd :=
    near_tube_inputs (Q := Q ∘ Prod.fst) (by linarith) he hy hv hw' hv' hb ht
      (hR₀.fst a) (hJ₀.fst a) (h₁.fst a) (h₂.fst a)
  apply near_free_matter (δ := δ ∘ Prod.fst) (t := t ∘ Prod.fst) (W := W ∘ Prod.fst) (x := (x,a)) hr he hy hv hw' hv' hj _ h0 _ _ hI
  · exact (hp.eventually hd).mono fun z hz => hz.comp z contDiffAt_fst
  · exact (hp.eventually hl).mono fun z hz => hz.comp (f := Prod.fst) z contDiffAt_fst
  obtain ⟨A,ha,hA⟩ := h₃.fst a
  filter_upwards [ha,hA.eventually_nhds] with z hz he'
  exact ⟨A,hz,he'⟩

end Dust.Spectral.Spatial
