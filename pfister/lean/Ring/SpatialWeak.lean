import Ring.SpatialColumn
import Mathlib.MeasureTheory.Function.Holder

noncomputable section
open MeasureTheory
open scoped BoundedContinuousFunction
namespace Dust.Spectral.Spatial
variable {s : ℝ}

private theorem bounded_mem (f : Domain →ᵇ ℂ) : MemLp f ⊤ volume :=
  memLp_top_of_bound f.continuous.aestronglyMeasurable ‖f‖
    (.of_forall f.norm_coe_le_norm)

private def boundedLift : (Domain →ᵇ ℂ) →L[ℝ] Lp ℂ ⊤ (volume : Measure Domain) :=
  let L : (Domain →ᵇ ℂ) →ₗ[ℝ] Lp ℂ ⊤ (volume : Measure Domain) := {
    toFun := fun f => (bounded_mem f).toLp f
    map_add' := fun f g => (bounded_mem f).toLp_add (bounded_mem g)
    map_smul' := fun c f => (bounded_mem f).toLp_const_smul c }
  L.mkContinuous 1 fun f => by
    rw [one_mul]
    apply Lp.norm_le_of_ae_bound_top (norm_nonneg _)
    filter_upwards [(bounded_mem f).coeFn_toLp] with p hp
    exact (congrArg norm hp).trans_le (f.norm_coe_le_norm p)

/-- Multiplication by the bounded representative of an Hˢ field acts on L². -/
def weakProduct (hs : 3/2 < s) : Coeff →L[ℝ] Coeff →L[ℝ] Coeff :=
  ((ContinuousLinearMap.mul ℝ ℂ).holderL volume ⊤ 2 2).comp
    (boundedLift.comp (sobolevEmbed hs))

theorem weakProduct_ae (hs : 3/2 < s) (a x : Coeff) :
    weakProduct hs a x =ᵐ[volume] fun p => sobolevEmbed hs a p * x p := by
  have he := (ContinuousLinearMap.mul ℝ ℂ).coeFn_holder (r := 2)
    ((bounded_mem (sobolevEmbed hs a)).toLp _) x
  refine he.trans ?_
  filter_upwards [(bounded_mem (sobolevEmbed hs a)).coeFn_toLp] with p hp
  rw [hp]
  rfl

end Dust.Spectral.Spatial
