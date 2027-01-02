import Ring.PatchMetric
import Ring.PatchDivide

noncomputable section
open Filter Topology
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 500000

variable {s r : ℝ} {hs : 3/2 < s} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E}

theorem near_patch_inverse {G : E → Space → Tensor} (hr : 1 ≤ r)
    (hg : ∀ᶠ z in 𝓝 x, ∀ i j, LocalPatch hs 0 r z (fun y p => G y p i j))
    (h0 : ∀ p, (G x p).det = -1) :
    ∀ᶠ z in 𝓝 x, ∀ i j, LocalPatch hs 0 r z (fun y p => (G y p)⁻¹ i j) := by
  have hd := patch_det hr hg.self_of_nhds
  obtain ⟨A,_,hA⟩ := hd.reciprocal hr (funext h0)
  filter_upwards [hg,hA,hd.negative hr h0] with z hz ha hn
  have hi := (patch_det hr hz).inverse_initial hr (fun p => (hn p).ne)
    ⟨fun _ => A z,contDiffAt_const,Eventually.of_forall fun _ => ha⟩
  intro i j
  apply (hi.mul (patch_adjugate hr hz i j)).congr
  filter_upwards with y
  funext p
  simp only [Pi.mul_apply,Matrix.inv_def,Matrix.smul_apply,Ring.inverse_eq_inv,smul_eq_mul]

theorem near_patch_metric {H : E → Space → Tensor} {δ : E → ℝ}
    (hr : 1 ≤ r) (hd : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ δ z) (h0 : δ x = 0)
    (hH : ∀ᶠ z in 𝓝 x, ∀ i j, LocalPatch hs 1 r z (fun y p => H y p i j)) :
    let G := fun y p => RelMotion.perturbed (δ y) (H y p)
    ∀ᶠ z in 𝓝 x, (∀ i j, LocalPatch hs 0 r z (fun y p => (G y p)⁻¹ i j)) ∧
      (∀ i j, LocalPatch hs 1 r z (fun y p => Dust.flat i j - (G y p)⁻¹ i j)) := by
  intro G
  have hh : ∀ᶠ z in 𝓝 x, ∀ i j, LocalPatch hs 1 r z
      (fun y p => G y p i j - RelMotion.flat i j) := by
    filter_upwards [hH,hd] with z hz hd'
    intro i j
    apply ((hz i j).scale (hd'.pow 2)).congr
    filter_upwards with y
    funext p
    simp [G,RelMotion.perturbed]
  have hg : ∀ᶠ z in 𝓝 x, ∀ i j, LocalPatch hs 0 r z (fun y p => G y p i j) := by
    filter_upwards [hh] with z hz
    intro i j
    have hc := (localPatch_one hs hr z).scale (contDiffAt_const (c := RelMotion.flat i j))
    apply (hc.add ((hz i j).forget_weight hr)).congr
    filter_upwards with y
    funext p
    simp
  have hx (p) : (G x p).det = -1 := by
    rw [show G x p = RelMotion.flat by simp [G,h0,RelMotion.perturbed_zero],RelMotion.flat_det]
  filter_upwards [hh,near_patch_inverse hr hg hx,
    ((patch_det hr hg.self_of_nhds).negative hr hx).eventually_nhds] with z hz hi hn
  refine ⟨hi,?_⟩
  intro i j
  have ht (k l : Index) := ((hz k l).mul (hi l j)).scale
    (contDiffAt_const (c := RelMotion.flat i k))
  apply (LocalPatch.sum Finset.univ (fun l _ =>
    LocalPatch.sum Finset.univ (fun k _ => ht k l))).congr
  filter_upwards [hn] with y hy
  funext p
  rw [← RelMotion.flat_eq]
  have he := congrArg (fun M : Tensor => M i j) (flat_gap (G y p) (hy p))
  simp only [Matrix.sub_apply,Matrix.mul_apply,Finset.sum_mul] at he
  rw [he]
  simp only [Finset.sum_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul,mul_assoc]

end Dust.Spectral.Spatial
#print axioms Dust.Spectral.Spatial.near_patch_metric
