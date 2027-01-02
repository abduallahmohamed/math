import Ring.LocalProduct
import Ring.Bootstrap
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 280000

open Filter Topology
variable {s : ℝ}


theorem patch_multiplier (hs : 3/2 < s) :
    ∃ T : Pieces → Pieces →L[ℝ] Pieces, ContDiff ℝ ∞ T ∧ T 0 = 0 ∧
      ∀ a b, (T a b).1 = strongMul hs a.1 b.1 ∧
        ∀ j, (T a b).2 j = strongMul hs (a.2 j) (b.2 j) := by
  obtain ⟨B,hB⟩ := shell_mul_exists hs
  let T := fun a : Pieces =>
    (ContinuousLinearMap.inl ℝ Coeff Shells).comp ((strongMul hs a.1).comp (.fst ℝ _ _)) +
    (ContinuousLinearMap.inr ℝ Coeff Shells).comp ((B a.2).comp (.snd ℝ _ _))
  refine ⟨T,by unfold T; fun_prop,?_,?_⟩
  · simp [T]
  · intro a b
    simp [T,hB]

private theorem reciprocal_eval {a : ℝ} {b : ℂ}
    (h : b - ((a : ℂ) * b - (-1) * b) = -1) : b = ((a⁻¹ : ℝ) : ℂ) := by
  have he : (a : ℂ) * b = 1 := by linear_combination -h
  rw [Complex.ofReal_inv]
  exact eq_inv_of_mul_eq_one_right he

theorem patch_resolvent (hs : 3/2 < s) {r : ℝ} {a c e b : Pieces} {f : Space → ℝ}
    (ha : Patch hs 0 r a f) (hc : Patch hs 0 r c (-1)) (he : Patch hs 0 r e 1)
    {T : Pieces → Pieces →L[ℝ] Pieces}
    (ht : ∀ u v, (T u v).1 = strongMul hs u.1 v.1 ∧
        ∀ j, (T u v).2 j = strongMul hs (u.2 j) (v.2 j))
    (hb : b - T (a-c) b = -e) : Patch hs 0 r b (fun x => (f x)⁻¹) := by
  constructor
  · intro p hp
    have h := congrArg (fun z : Pieces => sobolevEmbed hs z.1 p) hb
    simp only [Prod.fst_sub,Prod.fst_neg,(ht _ _).1,map_sub,map_neg,
      sub_apply,neg_apply,
      strongMul_apply,ha.1 p hp,hc.1 p hp,he.1 p hp,Pi.neg_apply,Pi.one_apply,
      Complex.ofReal_neg,Complex.ofReal_one] at h
    exact reciprocal_eval h
  intro j p hl hu
  have h := congrArg (fun z : Pieces => sobolevEmbed hs (z.2 j) p) hb
  simp only [Prod.snd_sub,Prod.snd_neg,sub_apply,
    neg_apply,(ht _ _).2,map_sub,map_neg,strongMul_apply,
    ha.2 j p hl hu,hc.2 j p hl hu,he.2 j p hl hu,rescale,pow_zero,one_mul,
    Pi.neg_apply,Pi.one_apply,Complex.ofReal_neg,Complex.ofReal_one] at h
  simp only [rescale,pow_zero,one_mul]
  exact reciprocal_eval h

end Dust.Spectral.Spatial
