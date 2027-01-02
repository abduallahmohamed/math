import Ring.ShellWindow
import Ring.ShellNewton
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 150000

open Filter Topology
variable {s : ℝ}

def sourceField (b : spatialAmp) (x : Space) := massWeight x * b x

theorem inner_coeff (hs : 3/2 < s) (q : ℕ) (c : ℝ) (hc : 0 < c) :
    ∃ T : Coeff →L[ℝ] Coeff, ∀ x (p : Domain),
      sobolevEmbed hs (T x) p = c^q • sobolevEmbed hs x (c • p) := by
  obtain ⟨A,hA⟩ := dilation_exists hs c hc
  refine ⟨c^q • A,fun x p => ?_⟩
  change sobolevEmbed hs (c^q • A x) p = _
  rw [map_smul,smul_apply,hA]

theorem source_rescale (hs : 3/2 < s-1) (q : ℕ) (c : ℝ) (b : sourceSpace hs) (p : Domain) :
    c^q • sobolevEmbed hs b.val.2 (c • p) =
      (rescale q c (sourceField b.val.1) p.ofLp : ℂ) := by
  rw [source_rep hs b (c • p),WithLp.ofLp_smul,Complex.real_smul,rescale,
    sourceField,← Complex.ofReal_mul]

theorem inner_source (hs : 3/2 < s-1) {r : ℝ} (hr : 1 ≤ r) :
    ∃ T : Coeff →L[ℝ] Coeff, ∀ b : sourceSpace hs,
      OnRing hs 4 (r/2) (sourceField b.val.1) (T b.val.2) := by
  obtain ⟨A,hA⟩ := inner_coeff hs 4 (r/2) (by linarith)
  exact ⟨A,fun b p _ _ => (hA _ p).trans (source_rescale hs 4 (r/2) b p)⟩

theorem source_widen (hs : 3/2 < s-1) {r : ℝ} (hr : 1 ≤ r) :
    ∃ T : (Coeff × Shells) →L[ℝ] Shells, ∀ (b : sourceSpace hs) (a : Shells),
      (∀ j, OnRing hs 4 (dyad r j) (sourceField b.val.1) (a j)) →
      SourceBands hs (dyad r) b.val.1 (T (b.val.2,a)) := by
  obtain ⟨L,hL⟩ := inner_source hs hr
  obtain ⟨A,hA⟩ := widen_exists hs 4
  exact ⟨A.comp (L.prodMap (.id ℝ Shells)),fun b a ha => hA _ _ _ _ (hL b) ha⟩

theorem dyad_bound {r : ℝ} (hr : 1 ≤ r) (j : ℕ) : r ≤ dyad r j :=
  le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by norm_num))

theorem fixed_outside (hs : 3/2 < s-1) {r : ℝ} (hr : 1 ≤ r) (u : Motion hs)
    (hu : ∀ x, r/2 ≤ radial x → (canonicalChart hs).u u x = 0) :
    FixedBand hs (dyad r) u := by
  intro j x hx
  have h := dyad_bound hr j
  have hp : 0 ≤ dyad r j := by linarith
  rw [movedPoint,hu,add_zero]
  rw [radial_scale,abs_of_nonneg hp]
  nlinarith [hx.1]

end Dust.Spectral.Spatial
