import Ring.ReducedRic

/-! Cartesian metric identities preceding the field solve. Only the metric
inverse and component symmetry are used, without any field equations. -/
noncomputable section
open scoped Matrix
namespace Dust.Fields

variable (F : Fields)

theorem lower_Γ (x : Space) (hi : F.g x * F.gi x = 1) (i j k : Index) :
    (∑ a, F.g x i a * F.Γ a j k x) =
      (partialD j (fun y => F.g y i k) x + partialD k (fun y => F.g y i j) x -
        partialD i (fun y => F.g y j k) x) / 2 := by
  let v : Vec := fun l =>
    partialD j (fun y => F.g y l k) x + partialD k (fun y => F.g y l j) x -
    partialD l (fun y => F.g y j k) x
  simp only [Γ, div_eq_mul_inv, ← Finset.sum_mul, ← mul_assoc]
  change (F.g x *ᵥ (F.gi x *ᵥ v)) i * 2⁻¹ = v i * 2⁻¹
  rw [Matrix.mulVec_mulVec, hi, Matrix.one_mulVec]

theorem metric_compatibility (hs : ∀ y i j, F.g y i j = F.g y j i)
    (x : Space) (hi : F.g x * F.gi x = 1) (i j k : Index) :
    partialD i (fun y => F.g y j k) x =
      ∑ a, (F.g x a k * F.Γ a i j x + F.g x j a * F.Γ a i k x) := by
  rw [Finset.sum_add_distrib]
  simp_rw [show ∀ a, F.g x a k = F.g x k a from fun a => hs x a k]
  rw [F.lower_Γ x hi k i j, F.lower_Γ x hi j i k]
  rw [show (fun y => F.g y k j) = (fun y => F.g y j k) from funext (fun y => hs y k j),
    show (fun y => F.g y k i) = (fun y => F.g y i k) from funext (fun y => hs y k i),
    show (fun y => F.g y j i) = (fun y => F.g y i j) from funext (fun y => hs y j i)]
  ring

/-- Lower the contracted connection before differentiating the gauge covector. -/
theorem gaugeCovector_explicit (x : Space) (hi : F.g x * F.gi x = 1) (k : Index) :
    F.gaugeCovector k x = ∑ i, ∑ j, F.gi x i j *
      ((partialD i (fun y => F.g y k j) x + partialD j (fun y => F.g y k i) x -
        partialD k (fun y => F.g y i j) x) / 2) := by
  simp_rw [← F.lower_Γ x hi k]
  simp only [gaugeCovector, lower, contracted, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact Finset.sum_congr rfl fun a _ => mul_left_comm _ _ _

end Dust.Fields
