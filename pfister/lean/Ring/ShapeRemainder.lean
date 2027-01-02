import Ring.DensityLap
noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral
variable {a b : ℝ} {n m : ℕ}
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096

lemma remove_lifted_part {E F V W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : E →L[ℝ] F) (M : V →L[ℝ] W) (H : E → V) (G : F → W)
    {x : E} {y p q : F} {w : W}
    (hc : ContDiffAt ℝ ∞ H x ∧ ContDiffAt ℝ ∞ G (L x) ∧
      ∀ᶠ z in 𝓝 x, G (L z) = M (H z)) (he : y = L x)
    (hq : q ∈ range L) (hw : w - fderiv ℝ G y (p+q) ∈ range M) :
    w - fderiv ℝ G y p ∈ range M := by
  subst y
  obtain ⟨v,rfl⟩ := hq
  obtain ⟨u,hu⟩ := hw
  have hh := (hc.1.differentiableAt (by simp)).hasFDerivAt
  have hg := (hc.2.1.differentiableAt (by simp)).hasFDerivAt
  have hfg : G ∘ L =ᶠ[𝓝 x] M ∘ H := hc.2.2
  have hd := (hg.comp x L.hasFDerivAt).unique
    ((M.hasFDerivAt.comp x hh).congr_of_eventuallyEq hfg)
  have hd' := DFunLike.congr_fun hd v
  change fderiv ℝ G (L x) (L v) = M (fderiv ℝ H x v) at hd'
  refine ⟨u + fderiv ℝ H x v,?_⟩
  rw [map_add,hu,← hd',map_add]
  abel

theorem shape_remainder {ba : 1 < a-1} {bb : 1 < b-1} {h : b ≤ a}
    {hn : a ≤ 2*n} {hm : b ≤ 2*m} {e : ThinIndex}
    {X : XY → DiskInput ba} {Y : XY → DiskInput bb}
    (hx : ContDiffAt ℝ 1 X 0) (hy : ContDiffAt ℝ 2 Y 0)
    (hc : CompatibleGravity ba bb h hn hm e (X 0))
    (he : lowerInput ba bb h ∘ X =ᶠ[𝓝 (0:XY)] Y)
    (hw : ∀ᶠ v in 𝓝 (0:XY), ∀ x, weightValue bb (diskArgs bb (Y v)).2 x = density (x+v)) :
    let ha : 1 < a := by linarith
    let hb : 1 < b := by linarith
    let G := physicalGravity bb hm e
    jetLap (G ∘ Y) - fderiv ℝ G (Y 0) (changeShape bb (diskArgs bb (jetLap Y)).1)
      ∈ range (lowerField ha hb h) := by
  intro ha hb G
  refine remove_lifted_part (lowerInput ba bb h) (lowerField ha hb h) (physicalGravity ba hn e)
    G hc he.eq_of_nhds.symm (density_lap ba bb h hy hw) ?_
  let q : DiskInput bb := (0,(diskArgs bb (jetLap Y)).2)
  have hp : changeShape bb (diskArgs bb (jetLap Y)).1 +
      q = jetLap Y :=
    Prod.ext (add_zero _) (zero_add _)
  rw [hp]
  exact gravity_remainder hx hy hc he
end Dust.Spectral
