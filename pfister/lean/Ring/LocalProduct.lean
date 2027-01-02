import Ring.PatchSource
import Ring.ShellCanonical
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 280000

open Filter Topology
variable {s : ℝ}


variable {r : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def LocalPatch (hs : 3/2 < s) (q : ℕ) (r : ℝ) (x : E) (f : E → Space → ℝ) : Prop :=
  ∃ A : E → Pieces, ContDiffAt ℝ ∞ A x ∧ ∀ᶠ y in 𝓝 x, Patch hs q r (A y) (f y)

def LocalSource (hs : 3/2 < s-1) (r : ℝ) (x : E) (f : E → Space → ℝ) : Prop :=
  ∃ B : E → weightedSource hs r, ContDiffAt ℝ ∞ B x ∧
    (∀ᶠ y in 𝓝 x, sourceField (amplitude hs r (B y)) = f y) ∧
    ∀ y z, amplitude hs r (B y) = amplitude hs r (B z) → B y = B z

variable {hs : 3/2 < s-1} {x : E} {f g : E → Space → ℝ} {q k : ℕ}

theorem LocalPatch.mul {t : ℝ} {ht : 3/2 < t}
    (hf : LocalPatch ht q r x f) (hg : LocalPatch ht k r x g) :
    LocalPatch ht (q+k) r x (f*g) := by
  obtain ⟨A,ha,hA⟩ := hf
  obtain ⟨B,hb,hB⟩ := hg
  obtain ⟨T,ht',hT⟩ := patch_product ht
  refine ⟨fun y => T (A y,B y),ht'.contDiffAt.comp x (ha.prodMk hb),?_⟩
  filter_upwards [hA,hB] with y hy hz
  exact hT _ _ _ _ _ _ _ hy hz

theorem LocalPatch.source (hf : LocalPatch hs 4 r x f) (hr : 1 ≤ r) :
    LocalSource hs r x f := by
  obtain ⟨A,ha,hA⟩ := hf
  obtain ⟨S,hS,hs'⟩ := patch_source (E := E) hs hr
  obtain ⟨P,hP,hpe,_⟩ := source_projector hs hr
  have hd := hs' A x ha (hA.mono fun y h => ⟨f y,h⟩)
  refine ⟨P ∘ S ∘ A,P.contDiff.contDiffAt.comp x hd,?_,?_⟩
  · filter_upwards [hA] with y hy
    simp only [Function.comp_apply,hP,hS _ _ hy]
  intro y z he
  simp only [Function.comp_apply,hP] at he
  exact (hpe _ _).mpr he

end Dust.Spectral.Spatial
