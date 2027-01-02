import Ring.ReferenceForce
import Ring.ModeKernel
open Dust.Finite
noncomputable section
namespace Dust.Spectral
variable {a : ℝ}
set_option maxHeartbeats 900000

theorem vector_lip (ha : 1 < a-1) (V : DiskVector (show 1 < a by linarith)) :
    ∃ K : NNReal, LipschitzWith K (Dust.Clock.asC ∘ vectorValue (show 1 < a by linarith) V) := by
  have h : 1 < a := by linarith
  obtain ⟨η,hη,hb⟩ := shape_bounds ha 1 one_pos
  let c := η / (‖V‖ + 1)
  have hc : 0 < c := by unfold c; positivity
  let X : DiskParams ha := (c • V, 0)
  have hx : ‖(liftParams ha X).1‖ < η := by
    rw [(lift_norms ha X).1]
    change ‖c • V‖ < η
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    unfold c
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    linarith
  have hr := lift_shape ha X
  have hd := shape_c1 hr
  have hl : LipschitzWith 1 (vectorValue h X.1) := by
    apply lipschitzWith_of_nnNorm_fderiv_le (hd.differentiable one_ne_zero)
    exact fun p => NNReal.coe_le_coe.mp (by simpa using (hb hr hd hx p).2)
  let L := c⁻¹ • Complex.equivRealProdCLM.symm.toContinuousLinearMap
  refine ⟨‖L‖₊ * 1, ?_⟩
  have he : Dust.Clock.asC ∘ vectorValue h V = L ∘ vectorValue h X.1 := by
    have hu : vectorValue h X.1 = c • vectorValue h V := by
      funext p
      simp [X,vectorValue,diskValue]
    rw [hu]
    funext x
    change Dust.Clock.asC _ = c⁻¹ • Complex.equivRealProdCLM.symm (c • vectorValue h V x)
    rw [map_smul,inv_smul_smul₀ hc.ne']
    rfl
  rw [he]
  exact L.lipschitzWith.comp hl

end Dust.Spectral
#print axioms Dust.Spectral.vector_lip
