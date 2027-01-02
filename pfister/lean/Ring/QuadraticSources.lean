import Ring.LocalProduct
import Ring.PatchNewton
import Ring.PatchDerivatives
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 280000

open Filter Topology
variable {s : ℝ}


variable {r : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {hs : 3/2 < s-1} {x : E} {u : E → Motion hs}

def LocalMotion (hs : 3/2 < s-1) (r : ℝ) (x : E) (u : E → Motion hs) : Prop :=
  ContDiffAt ℝ ∞ u x ∧ u x = 0 ∧
    ∀ᶠ y in 𝓝 x, ∀ p, r/2 ≤ radial p → (canonicalChart hs).u (u y) p = 0

theorem LocalMotion.lift (hu : LocalMotion hs r x u)
    {b : E → weightedSource hs r} (hb : ContDiffAt ℝ ∞ b x)
    {q : ℕ} {F : Motion hs → weightedSource hs r → Space → ℝ}
    (h : ∃ A : Motion hs × weightedSource hs r → Pieces, (∀ c, ContDiffAt ℝ ∞ A (0,c)) ∧
      ∀ᶠ v in 𝓝 (0 : Motion hs), (∀ p, r/2 ≤ radial p → (canonicalChart hs).u v p = 0) →
        ∀ c, Patch hs q r (A (v,c)) (F v c)) :
    LocalPatch hs q r x (fun y => F (u y) (b y)) := by
  obtain ⟨A,ha,hA⟩ := h
  have ht : Tendsto u (𝓝 x) (𝓝 0) := hu.2.1 ▸ hu.1.continuousAt.tendsto
  have hd : ContDiffAt ℝ ∞ A (u x,b x) := by rw [hu.2.1]; exact ha _
  refine ⟨fun y => A (u y,b y),hd.comp x (hu.1.prodMk hb),?_⟩
  filter_upwards [ht.eventually hA,hu.2.2] with y hy hz
  exact hy hz _

def atGradient (hs : 3/2 < s-1) (r : ℝ) (i : Fin 3) (v : Motion hs) (c : weightedSource hs r) :=
  partialD i.succ (physicalNewton (movingDensity (canonicalChart hs) v (amplitude hs r c))) ∘
    movedPoint (canonicalChart hs) v

def atHessian (hs : 3/2 < s-1) (r : ℝ) (i k : Fin 3) (v : Motion hs) (c : weightedSource hs r) :=
  partialD k.succ (partialD i.succ
    (physicalNewton (movingDensity (canonicalChart hs) v (amplitude hs r c)))) ∘
    movedPoint (canonicalChart hs) v

theorem quadratic_sources (hr : 1 ≤ r) (hu : LocalMotion hs r x u)
    {b c : E → weightedSource hs r} (hb : ContDiffAt ℝ ∞ b x) (hc : ContDiffAt ℝ ∞ c x)
    (i k : Fin 3) :
    LocalSource hs r x (fun y => atGradient hs r i (u y) (b y) * atGradient hs r k (u y) (c y)) ∧
    LocalSource hs r x (fun y => pulledNewton hs (u y) (b y).val.1 *
      atHessian hs r i k (u y) (c y)) := by
  have hi := hu.lift hb (q := 2) (F := atGradient hs r i) (patch_gradient hs hr i)
  have hk := hu.lift hc (q := 2) (F := atGradient hs r k) (patch_gradient hs hr k)
  have hp := hu.lift hb (q := 1) (F := fun v a => pulledNewton hs v a.val.1) (patch_newton hs hr)
  have hh := hu.lift hc (q := 3) (F := atHessian hs r i k) (patch_hessian hs hr i k)
  exact ⟨(hi.mul hk).source hr,(hp.mul hh).source hr⟩

end Dust.Spectral.Spatial
