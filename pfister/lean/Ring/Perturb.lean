import Ring.BoundedOps
import Ring.Bootstrap

noncomputable section
namespace Dust.Spectral
open Dust.Bootstrap

variable {s : ℝ} {n : ℕ}

def perturb (n : ℕ) (s : ℝ) (A : Op) : Op := (qAction n s).op.comp A

theorem perturb_bound {A : Op} (h : ‖(qAction n s).op‖ * ‖A‖ < 1) :
    ‖perturb n s A‖ < 1 := ((qAction n s).op.opNorm_comp_le A).trans_lt h

theorem perturb_compat (n : ℕ) (hs : 0 ≤ s) {A C : Op}
    (hc : ∀ x, realize (s-1) (A x) = realize (-1) (C (inclusion hs x))) (x : Pair) :
    inclusion hs (perturb n s A x) = perturb n 0 C (inclusion hs x) := by
  apply realize_injective 0
  simp only [perturb,ContinuousLinearMap.comp_apply,inclusion_spec,(qAction n s).spec,
    (qAction n 0).spec,hc, zero_sub]

theorem weak_reconstruction (hs : 0 ≤ s) (hn : s ≤ 2*n)
    {v b : Pair} {C : Op}
    (he : Lmap (realize 0 v) = realize (-1) (C v) + realize (s-1) b) :
    (1 - perturb n 0 C) v = inclusion hs ((sAction n hn).op v + (qAction n s).op b) := by
  apply realize_injective 0
  have hh := Smap_add_Qmap_Lmap n (realize 0 v)
  rw [he,map_add] at hh
  rw [inclusion_spec,map_add,(sAction n hn).spec,(qAction n s).spec]
  simp only [sub_apply,one_apply_eq_self,map_sub,perturb,ContinuousLinearMap.comp_apply,
    (qAction n 0).spec,zero_sub]
  exact sub_eq_iff_eq_add.mpr (hh.symm.trans (by abel))

/-- The weak distributional equation plus two compatible small bounds imply
strong Sobolev membership. The first-order perturbations A and C represent
the same expression at levels s and 0 respectively. -/
theorem perturb_gain (hs : 0 ≤ s) (hn : s ≤ 2*n) {A C : Op} {v b : Pair}
    (ha : ‖(qAction n s).op‖ * ‖A‖ < 1)
    (hw : ‖(qAction n 0).op‖ * ‖C‖ < 1)
    (hc : ∀ x, realize (s-1) (A x) = realize (-1) (C (inclusion hs x)))
    (he : Lmap (realize 0 v) = realize (-1) (C v) + realize (s-1) b) :
    Regular s (realize 0 v) := by
  obtain ⟨x,⟨_,hx⟩,_⟩ := lift_unique (inclusion hs) (perturb_bound ha) (perturb_bound hw)
    (perturb_compat n hs hc) (weak_reconstruction hs hn he)
  apply (realize_iff s _).mp
  exact ⟨x, (inclusion_spec hs x).symm.trans (congrArg (realize 0) hx)⟩

end Dust.Spectral
#print axioms Dust.Spectral.perturb_gain
