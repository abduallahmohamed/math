import Ring.ForceCompat
noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral
variable {a b : ℝ} {n m : ℕ}
set_option maxHeartbeats 1050000
set_option synthInstance.maxSize 4096

def jetLap {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (Z : XY → E) :=
  ∑ i : Fin 2, fderiv ℝ (fderiv ℝ Z) 0 (Finite.xy (axes i)) (Finite.xy (axes i))

lemma jetLap_transfer {E F V W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : E →L[ℝ] F) (M : V →L[ℝ] W) (H : E → V) (G : F → W)
    {X : XY → E} {Y : XY → F} (hx : ContDiffAt ℝ 1 X 0) (hy : ContDiffAt ℝ 2 Y 0)
    (hc : ContDiffAt ℝ ∞ H (X 0) ∧ ContDiffAt ℝ ∞ G (L (X 0)) ∧
      ∀ᶠ y in 𝓝 (X 0), G (L y) = M (H y))
    (he : L ∘ X =ᶠ[𝓝 (0:XY)] Y) :
    jetLap (G ∘ Y) - fderiv ℝ G (Y 0) (jetLap Y) ∈ range M := by
  have hu : Y 0 = L (X 0) := he.eq_of_nhds.symm
  have hg : ContDiffAt ℝ 2 G (Y 0) := by
    rw [hu]
    exact hc.2.1.of_le (by simp)
  have hd : fderiv ℝ Y 0 = L.comp (fderiv ℝ X 0) :=
    he.fderiv_eq.symm.trans (L.hasFDerivAt.comp 0 (hx.differentiableAt one_ne_zero).hasFDerivAt).fderiv
  have ht := shift_laplacian_lift (H:=H) (G:=G) (Y:=G ∘ Y) (u:=X 0) L M hy hg
    (hc.1.of_le (by simp)) hc.2.2 (EventuallyEq.refl _ _) hu
    (fun i : Fin 2 => Finite.xy (axes i)) (fun i => fderiv ℝ X 0 (Finite.xy (axes i)))
    (fun i => by rw [hd]; rfl)
  exact ⟨_,ht.symm⟩

theorem gravity_remainder {ba : 1 < a-1} {bb : 1 < b-1} {h : b ≤ a}
    {hn : a ≤ 2*n} {hm : b ≤ 2*m} {e : ThinIndex}
    {X : XY → DiskInput ba} {Y : XY → DiskInput bb}
    (hx : ContDiffAt ℝ 1 X 0) (hy : ContDiffAt ℝ 2 Y 0)
    (hc : CompatibleGravity ba bb h hn hm e (X 0))
    (he : lowerInput ba bb h ∘ X =ᶠ[𝓝 (0:XY)] Y) :
    let ha : 1 < a := by linarith
    let hb : 1 < b := by linarith
    let G := physicalGravity bb hm e
    jetLap (G ∘ Y) - fderiv ℝ G (Y 0) (jetLap Y) ∈ range (lowerField ha hb h) := by
  intro ha hb G
  exact jetLap_transfer (lowerInput ba bb h) (lowerField ha hb h) (physicalGravity ba hn e)
    G hx hy hc he
end Dust.Spectral
