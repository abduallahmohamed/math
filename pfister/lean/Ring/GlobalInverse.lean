import Ring.Density
import Mathlib.Topology.MetricSpace.Contracting

noncomputable section
namespace Dust.Finite

variable {u : XY → XY} {k : NNReal}

theorem small_lower (hk : k < 1) (hu : LipschitzWith k u) :
    AntilipschitzWith (1-k)⁻¹ (fun p => p + u p) := by
  simpa only [inv_one, id_eq] using
    AntilipschitzWith.id.add_lipschitzWith hu (by simpa only [inv_one] using hk)

/-- Solve X(p) = y by iterating p ↦ y - u(p) in the complete plane. -/
theorem small_bijective (hk : k < 1) (hu : LipschitzWith k u) :
    Function.Bijective (fun p => p + u p) := by
  refine ⟨(small_lower hk hu).injective, ?_⟩
  intro y
  have hc : ContractingWith k (fun p => y - u p) := by
    refine ⟨hk, LipschitzWith.of_dist_le_mul fun p q => ?_⟩
    rw [dist_sub_left]
    exact hu.dist_le_mul p q
  refine ⟨ContractingWith.fixedPoint _ hc, ?_⟩
  exact ((sub_eq_iff_eq_add.mp hc.fixedPoint_isFixedPt).symm)

theorem small_inverse_lipschitz (hk : k < 1) (hu : LipschitzWith k u) :
    LipschitzWith (1-k)⁻¹ (Function.invFun (fun p => p + u p)) :=
  (small_lower hk hu).to_rightInverse (Function.rightInverse_invFun (small_bijective hk hu).surjective)

end Dust.Finite
#print axioms Dust.Finite.small_bijective
#print axioms Dust.Finite.small_inverse_lipschitz
