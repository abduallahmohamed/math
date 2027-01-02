import Ring.Perturb

noncomputable section
open scoped ContDiff
namespace Dust.Spectral
open Dust.Bootstrap

variable {s : ℝ} {n : ℕ} {r : ℕ∞ω}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {t : Set P}
  {A C : P → Op} {v b : P → Pair}

/-- The strong solution varies smoothly if the strong forcing, strong
perturbation and weak field do. No differentiability of C is required. -/
theorem perturb_response (hs : 0 ≤ s) (hn : s ≤ 2*n)
    (hA : ContDiffOn ℝ r A t) (hv : ContDiffOn ℝ r v t) (hb : ContDiffOn ℝ r b t)
    (ha : ∀ p ∈ t, ‖(qAction n s).op‖ * ‖A p‖ < 1)
    (hw : ∀ p ∈ t, ‖(qAction n 0).op‖ * ‖C p‖ < 1)
    (hc : ∀ p ∈ t, ∀ x, realize (s-1) (A p x) = realize (-1) (C p (inclusion hs x)))
    (he : ∀ p ∈ t, Lmap (realize 0 (v p)) = realize (-1) (C p (v p)) + realize (s-1) (b p)) :
    ∃ u : P → Pair, ContDiffOn ℝ r u t ∧ ∀ p ∈ t, realize s (u p) = realize 0 (v p) := by
  let a := fun p => perturb n s (A p)
  have h : ContDiffOn ℝ r a t :=
    (contDiffOn_const (c := (qAction n s).op)).clm_comp hA
  let rhs := fun p => (sAction n hn).op (v p) + (qAction n s).op (b p)
  have hr : ContDiffOn ℝ r rhs t :=
    ((sAction n hn).op.contDiff.comp_contDiffOn hv).add
      ((qAction n s).op.contDiff.comp_contDiffOn hb)
  refine ⟨fun p => solve (a p) (rhs p),solve_contDiffOn h hr (fun p hp => perturb_bound (ha p hp)),?_⟩
  intro p hp
  have high := perturb_bound (ha p hp)
  have low := perturb_bound (hw p hp)
  have hj := solve_agree (inclusion hs) high low (perturb_compat n hs (hc p hp)) (rhs p)
  have hj' := hj.trans (solve_unique low (weak_reconstruction hs hn (he p hp))).symm
  exact (inclusion_spec hs _).symm.trans (congrArg (realize 0) hj')

end Dust.Spectral
#print axioms Dust.Spectral.perturb_response
