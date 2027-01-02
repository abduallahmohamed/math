import Ring.PatchArithmetic
import Ring.PatchZero

noncomputable section
open Filter Topology
open scoped ContDiff
namespace Dust.Spectral.Spatial

variable {s r : ℝ} {hs : 3/2 < s}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {G : E → Space → Tensor}

theorem LocalPatch.prod {ι : Type*} (hr : 1 ≤ r) (I : Finset ι) {F : ι → E → Space → ℝ}
    (h : ∀ i ∈ I, LocalPatch hs 0 r x (F i)) :
    LocalPatch hs 0 r x (∏ i ∈ I, F i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact localPatch_one hs hr x
  | @insert i I hi ih =>
    rw [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem patch_det (hr : 1 ≤ r) (hG : ∀ i j, LocalPatch hs 0 r x (fun y p => G y p i j)) :
    LocalPatch hs 0 r x (fun y p => (G y p).det) := by
  let F := fun (σ : Equiv.Perm Index) (i : Index) (y : E) (p : Space) => G y p (σ i) i
  let c := fun σ : Equiv.Perm Index => ((Equiv.Perm.sign σ : ℤ) : ℝ)
  have h (σ : Equiv.Perm Index) :
      LocalPatch hs 0 r x (fun y => c σ • (∏ i, F σ i) y) :=
    (LocalPatch.prod hr Finset.univ (F := F σ) (fun i _ => hG (σ i) i)).scale
      (contDiffAt_const (c := c σ))
  apply (LocalPatch.sum Finset.univ (fun σ _ => h σ)).congr
  filter_upwards with y
  funext p
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.prod_apply, F, c,
    Matrix.det_apply']

theorem patch_adjugate (hr : 1 ≤ r)
    (hG : ∀ i j, LocalPatch hs 0 r x (fun y p => G y p i j)) (i j : Index) :
    LocalPatch hs 0 r x (fun y p => (G y p).adjugate i j) := by
  simp only [Matrix.adjugate_apply]
  apply patch_det (G := fun y p => (G y p).updateRow j (Pi.single i 1)) hr
  intro k l
  by_cases h : k = j
  · subst k
    simp only [Matrix.updateRow_self]
    apply ((localPatch_one hs hr x).scale
      (contDiffAt_const (c := ((Pi.single i 1 : Index → ℝ) l)))).congr
    filter_upwards with y
    funext p
    simp
  simp only [Matrix.updateRow_ne h]
  exact hG k l

end Dust.Spectral.Spatial
