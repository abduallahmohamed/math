import Ring.TubeVelocity
import Ring.BranchCenter
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 280000

open Filter Topology
variable {s : ℝ}

open Dust.Finite Dust.Clock Dust.RelMotion
variable {r ε : ℝ} {hs : 3/2 < s-1} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {u : E → Motion hs} {δ t : E → ℝ} {W : E → XY → XY} {b : E → SourceArray hs r}

def TubeInputs (hs : 3/2 < s-1) (r : ℝ) (x : E) (u : E → Motion hs) (ε : ℝ)
    (W : E → XY → XY) (b : E → SourceArray hs r) : Prop :=
  ∃ (R J : E → Space → ℝ) (V : E → Space → XY) (H : E → Space → Tensor),
    MatterInputs hs r x R J V H ∧ ∀ᶠ y in 𝓝 x, ∀ p,
      let a := tubeLabel ε (W x) p
      rad a ≤ 2 → R y p = radiusAt ε (W y) a ∧ J y p = areaAt (W y) a ∧
        V y p = sectionVelocity (W y) a ∧
        H y p = onRing ε (W y) (physicalBranch hs r (u y) (b y)) a

theorem tube_matter (hr : 8 ≤ r) (he : ε ∈ Set.Ioc (0:ℝ) (1/24))
    (hy : BaselineChart (W x)) (hu : LocalMotion hs r x u) (hw : TubeLabels hs x u ε W)
    (hb : ContDiffAt ℝ ∞ b x) (hd : ContDiffAt ℝ ∞ δ x) (h0 : δ x = 0)
    (hl : ContDiffAt ℝ ∞ (fun y => Real.sqrt (t y / ε)) x)
    (h : TubeInputs hs r x u ε W b) : CompactMatter hs r x u δ ε t W b := by
  obtain ⟨R,J,V,H,hM,hA⟩ := h
  have hr' : 4 ≤ r := by linarith
  let L := fun y => Real.sqrt (t y / ε)
  let G := fun y => physicalBranch hs r (u y) (b y)
  let v := fun y p => fourVelocity (δ y) (R y p) (L y) (V y p) (H y p)
  obtain ⟨hv,hρ⟩ := patch_physical (by linarith) hd hl h0 hM (tube_density hs hr' he hy x) ε
  apply compact_matter hr' he hu hw hb hd

  · apply hρ.congr
    filter_upwards [hw,hA] with y hW hY
    funext p
    have ht := tube_transport he hW.1 hW.2.1 (W x) p
    simp only [Function.comp_apply] at ht
    simp only [spatialScaledDensity,spatialDensity,hW.2.2 p,ht]
    by_cases hp : rad (tubeLabel ε (W x) p) ≤ 2
    · obtain ⟨hR,hJ,hV,hH⟩ := hY p hp
      rw [hR,hJ,hV,hH]
      rfl
    have hz := normalizedWeight_spec.1.vacuum (rad (tubeLabel ε (W x) p)) (by linarith)
    change density (tubeLabel ε (W x) p) = 0 at hz
    unfold tubeLabel at hz
    simp [scaledDensity,tubeLabel,hz]
  intro i
  obtain ⟨P,hP,hp⟩ := moved_coordinates hu hr
  have hi := hM.radius.inverse_initial (by linarith) (fun p => (hM.positive p).ne') hM.radiusInv
  apply (masked_patch (V := v) (P := P) (tube_velocity_cut hs hr' he hy x) hi hv hP i).congr
  filter_upwards [hw,hA,hp] with y hW hY hQ
  funext p
  have ht := tube_transport_section he hW.1 hW.2.1 (W x) p
  simp only [Function.comp_apply,← hW.2.2 p] at ht
  apply congrArg (fun w : Dust.Vec => w i)
    (masked_eq (v := ringVelocity (δ y) ε (t y) (W y) (G y)) ht ?_)
  intro h
  obtain ⟨hR,_,hV,hH⟩ := hY p h
  refine ⟨hR,?_,hQ p (tube_label_bound he hy h)⟩
  unfold v
  rw [hR,hV,hH]
  rfl

end Dust.Spectral.Spatial
