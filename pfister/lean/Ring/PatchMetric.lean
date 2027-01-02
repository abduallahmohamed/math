import Ring.PatchUniform
import Ring.EinsteinSource
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 280000

open Filter Topology
variable {s : ℝ}

variable {r : ℝ} {hs : 3/2 < s} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E}


theorem flat_gap (G : Tensor) (hn : G.det < 0) :
    RelMotion.flat - G⁻¹ = RelMotion.flat * (G - RelMotion.flat) * G⁻¹ := by
  have hf : RelMotion.flat * RelMotion.flat = 1 := by
    have hi := Matrix.mul_nonsing_inv RelMotion.flat
      (by rw [RelMotion.flat_det]; simp)
    rwa [flat_inverse] at hi
  rw [mul_sub,hf,sub_mul,one_mul,mul_assoc,Matrix.mul_nonsing_inv _
    (isUnit_iff_ne_zero.mpr hn.ne),mul_one]

theorem patch_metric {H : E → Space → Tensor} {δ : E → ℝ}
    (hr : 1 ≤ r) (hd : ContDiffAt ℝ ∞ δ x) (h0 : δ x = 0)
    (hH : ∀ i j, LocalPatch hs 1 r x (fun y p => H y p i j)) :
    let G := fun y p => RelMotion.perturbed (δ y) (H y p)
    (∀ i j, LocalPatch hs 0 r x (fun y p => (G y p)⁻¹ i j)) ∧
    (∀ i j, LocalPatch hs 1 r x (fun y p => Dust.flat i j - (G y p)⁻¹ i j)) := by
  intro G
  have hh (i j) : LocalPatch hs 1 r x (fun y p => G y p i j - RelMotion.flat i j) := by
    apply ((hH i j).scale (hd.pow 2)).congr
    filter_upwards with y
    funext p
    simp [G,RelMotion.perturbed]
  have hg (i j) : LocalPatch hs 0 r x (fun y p => G y p i j) := by
    have hc := (localPatch_one hs hr x).scale (contDiffAt_const (c := RelMotion.flat i j))
    apply (hc.add ((hh i j).forget_weight hr)).congr
    filter_upwards with y
    funext p
    simp
  have hx (p) : (G x p).det = -1 := by
    rw [show G x p = RelMotion.flat by simp [G,h0,RelMotion.perturbed_zero],RelMotion.flat_det]
  have hi := patch_inverse hr hg hx
  refine ⟨hi,?_⟩
  intro i j
  have ht (k l : Index) := ((hh k l).mul (hi l j)).scale
    (contDiffAt_const (c := RelMotion.flat i k))
  apply (LocalPatch.sum Finset.univ (fun l _ =>
    LocalPatch.sum Finset.univ (fun k _ => ht k l))).congr
  filter_upwards [(patch_det hr hg).negative hr hx] with y hy
  funext p
  rw [← RelMotion.flat_eq]
  have he := congrArg (fun M : Tensor => M i j) (flat_gap (G y p) (hy p))
  simp only [Matrix.sub_apply,Matrix.mul_apply,Finset.sum_mul] at he
  rw [he]
  simp only [Finset.sum_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul,mul_assoc]

end Dust.Spectral.Spatial
