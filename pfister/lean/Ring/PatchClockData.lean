import Ring.PatchMatter

noncomputable section
open Dust.Finite Dust.RelMotion Filter Topology
open scoped ContDiff
namespace Dust.Spectral.Spatial
variable {s r : ℝ} {hs : 3/2 < s} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E}

private theorem clock_pairing {G : E → Space → Tensor} {v w : E → Space → Dust.Vec}
    (hg : ∀ i j, LocalPatch hs 0 r x (fun y p => G y p i j))
    (hv : ∀ i, LocalPatch hs 0 r x (fun y p => v y p i))
    (hw : ∀ i, LocalPatch hs 0 r x (fun y p => w y p i)) :
    LocalPatch hs 0 r x (fun y p => Dust.pairing (G y p) (v y p) (w y p)) := by
  apply (LocalPatch.sum Finset.univ (fun i _ => LocalPatch.sum Finset.univ
    (fun j _ => ((hg i j).mul (hv i)).mul (hw j)))).congr
  filter_upwards with y
  funext p
  simp only [Finset.sum_apply,Pi.mul_apply,Dust.pairing]

theorem patch_coefficients {δ : E → ℝ} {R : E → Space → ℝ}
    {V : E → Space → XY} {H : E → Space → Tensor}
    (hr : 1 ≤ r) (hd : ContDiffAt ℝ ∞ δ x) (hR : LocalPatch hs 0 r x R)
    (hV₁ : LocalPatch hs 0 r x (fun y p => (V y p).1))
    (hV₂ : LocalPatch hs 0 r x (fun y p => (V y p).2))
    (hH : ∀ i j, LocalPatch hs 0 r x (fun y p => H y p i j)) :
    LocalPatch hs 0 r x (fun y p => coeffA (δ y) (V y p) (H y p)) ∧
    LocalPatch hs 0 r x (fun y p => coeffC (δ y) (R y p) (H y p)) ∧
    LocalPatch hs 0 r x (fun y p => coeffD (δ y) (R y p) (V y p) (H y p)) ∧
    ∀ i j, LocalPatch hs 0 r x (fun y p => RelMotion.perturbed (δ y) (H y p) i j) := by
  let G := fun y p => RelMotion.perturbed (δ y) (H y p)
  let v := fun y p => RelMotion.meridian (δ y) (V y p)
  let w := fun y p => phiVec (R y p)
  have hc (c : ℝ) : LocalPatch hs 0 r x (fun _ _ => c) := by
    apply ((localPatch_one hs hr x).scale (contDiffAt_const (c := c))).congr
    filter_upwards with y
    funext p
    simp
  have hg (i j : Index) : LocalPatch hs 0 r x (fun y p => G y p i j) :=
    (hc (RelMotion.flat i j)).add ((hH i j).scale (hd.pow 2))
  have hv (i : Index) : LocalPatch hs 0 r x (fun y p => v y p i) := by
    fin_cases i <;> simp [v,RelMotion.meridian,RelMotion.velocity]
    · exact hc 1
    · exact hV₁.scale hd
    · exact hc 0
    · exact hV₂.scale hd
  have hw (i : Index) : LocalPatch hs 0 r x (fun y p => w y p i) := by
    fin_cases i <;> simp [w,phiVec] <;> first | exact hc 0 | exact hR
  exact ⟨clock_pairing hg hv hv,clock_pairing hg hw hw,(clock_pairing hH hv hw).scale hd,hg⟩

end Dust.Spectral.Spatial
