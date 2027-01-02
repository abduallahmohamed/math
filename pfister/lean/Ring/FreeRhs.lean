import Ring.FreeLaw
import Ring.BranchCenter
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 800000

open Filter Topology
variable {s : ℝ}

open Dust.Finite
variable {r : ℝ} {hs : 3/2 < s-1} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {u : E → Motion hs} {δ : E → ℝ} {b : E → Index → Index → weightedSource hs r}

variable {d : ℝ} {bb : 1 < d-1} {Q : E → FreeArgs bb}

def FreeCompact (hs : 3/2 < s-1) (r : ℝ) (x : E) (u : E → Motion hs)
    (δ : E → ℝ) (ε : ℝ) (t : E → ℝ) (W : E → XY → XY)
    (bb : 1 < d-1) (Q : E → FreeArgs bb) (b : E → SourceArray hs r) :=
  ∀ i j, ∃ A : E → Coeff, ContDiffAt ℝ ∞ A x ∧
    ∀ᶠ y in 𝓝 x,
    let F := fun p => independentMatter (δ y) ε (t y) (W y) (freeVelocity bb (Q y)) (freeWeight bb (Q y))
        (physicalBranch hs r (u y) (b y)) (movedPoint (canonicalChart hs) (u y) p) i j
    (∀ p : Domain, sobolevEmbed hs (A y) p = (F p.ofLp : ℂ)) ∧
      ∀ p, r ≤ radial p → F p = 0

private theorem replace_matter (M N A B : ℝ) :
    M + A + B - M + N = N + A + B := by ring

private theorem free_difference (δ ε t : ℝ) (W : XY → XY) (q : FreeArgs bb)
    (H : Metric) (p : Space) (i j : Index) :
    einsteinSource δ ε t W H p i j - spatialMatterRhs δ ε t W H p i j +
      independentMatter δ ε t W (freeVelocity bb q) (freeWeight bb q) H p i j =
    freeSource bb δ ε t W q H p i j :=
  replace_matter (spatialMatterRhs δ ε t W H p i j)
    (independentMatter δ ε t W (freeVelocity bb q) (freeWeight bb q) H p i j)
    (metricTraceD2 H Dust.flat i j p - metricTraceD2 H (trialMetric δ H p)⁻¹ i j p)
    (2 * δ^2 * quadRic H (trialMetric δ H p)⁻¹ i j p)

theorem free_branch_rhs {ε : ℝ} {t : E → ℝ} {W : E → XY → XY}
    (hr : 1 ≤ r) (hu : LocalMotion hs r x u) (hb : ContDiffAt ℝ ∞ b x)
    (hd : ContDiffAt ℝ ∞ δ x) (h0 : δ x = 0)
    (hm : FreeCompact hs r x u δ ε t W bb Q b) :
    ∃ A : E → SourceArray hs r, ContDiffAt ℝ ∞ A x ∧
      (∀ᶠ y in 𝓝 x, branchMetric hs r (u y) (A y) =
        freeSource bb (δ y) ε (t y) (W y) (Q y) (physicalBranch hs r (u y) (b y))) ∧
      ∀ y z, (∀ i j, amplitude hs r (A y i j) = amplitude hs r (A z i j)) → A y = A z := by
  apply branch_lift (F := fun y =>
    freeSource bb (δ y) ε (t y) (W y) (Q y) (physicalBranch hs r (u y) (b y))) hr hu
  intro i j
  have hg := gravity_patch (b := b) hr hu
    (fun k l => contDiffAt_pi.mp (contDiffAt_pi.mp hb k) l) hd h0 ε t W i j
  obtain ⟨A,ha,hA⟩ := hm i j
  let F := fun y p => independentMatter (δ y) ε (t y) (W y) (freeVelocity bb (Q y)) (freeWeight bb (Q y))
    (physicalBranch hs r (u y) (b y)) (movedPoint (canonicalChart hs) (u y) p) i j
  apply (hg.add (compact_patch (f := F) hr ha hA)).congr
  filter_upwards with y
  funext p
  exact free_difference (bb := bb) (δ y) ε (t y) (W y) (Q y)
    (physicalBranch hs r (u y) (b y)) (movedPoint (canonicalChart hs) (u y) p) i j

variable {a : SourceArray hs r} {ε : ℝ} {t : E → ℝ} {W : E → XY → XY}

def FreeTrialPatch (hs : 3/2 < s-1) (r : ℝ) (x : E) (a : SourceArray hs r)
    (u : E → Motion hs) (δ : E → ℝ) (ε : ℝ) (t : E → ℝ) (W : E → XY → XY)
    (bb : 1 < d-1) (Q : E → FreeArgs bb) :=
  FreeCompact hs r (x,a) (u ∘ Prod.fst) (δ ∘ Prod.fst) ε (t ∘ Prod.fst)
    (W ∘ Prod.fst) bb (Q ∘ Prod.fst) Prod.snd

theorem free_field_rhs (hr : 1 ≤ r) (hu : LocalMotion hs r x u)
    (hd : ContDiffAt ℝ ∞ δ x) (h0 : δ x = 0)
    (hm : FreeTrialPatch hs r x a u δ ε t W bb Q) :
    ∃ A : E × SourceArray hs r → SourceArray hs r, ContDiffAt ℝ ∞ A (x,a) ∧
      (∀ᶠ y in 𝓝 (x,a), branchMetric hs r (u y.1) (A y) =
        freeSource bb (δ y.1) ε (t y.1) (W y.1) (Q y.1) (physicalBranch hs r (u y.1) y.2)) ∧
      ∀ y z, (∀ i j, amplitude hs r (A y i j) = amplitude hs r (A z i j)) → A y = A z := by
  have hv : LocalMotion hs r (x,a) (u ∘ Prod.fst) :=
    ⟨hu.1.comp _ contDiffAt_fst,hu.2.1,(show Tendsto Prod.fst (𝓝 (x,a)) (𝓝 x) from continuousAt_fst).eventually hu.2.2⟩
  exact free_branch_rhs hr hv contDiffAt_snd (hd.comp _ contDiffAt_fst) h0 hm

end Dust.Spectral.Spatial
