import Ring.MirrorDerivative
noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set
namespace Dust.Spectral
variable {a : ℝ} {n : ℕ}
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 2048

theorem small_shape (ha : 1 < a-1) :
    let h : 1 < a := by linarith
    ∀ᶠ V : DiskVector h in 𝓝 0, Separated (vectorValue h V) := by
  intro h
  let L := Complex.equivRealProdCLM.symm.toContinuousLinearMap
  let c := (4 * (‖L‖ + 1))⁻¹
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨η,hη,hb⟩ := shape_bounds ha c hc
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
    (show ‖(0 : DiskVector h)‖ < η by simpa using hη)] with V hv
  let X : DiskParams ha := (V,0)
  have hx : ‖(liftParams ha X).1‖ < η := by rw [(lift_norms ha X).1]; exact hv
  have hr := lift_shape ha X
  have hd := shape_c1 hr
  have hl : LipschitzWith ⟨c,hc.le⟩ (vectorValue h V) := by
    apply lipschitzWith_of_nnNorm_fderiv_le (hd.differentiable one_ne_zero)
    exact fun p => NNReal.coe_le_coe.mp (hb hr hd hx p).2
  have hz : LipschitzWith (‖L‖₊ * ⟨c,hc.le⟩) (asC ∘ vectorValue h V) := L.lipschitzWith.comp hl
  have ht : |(1:ℝ)| * (↑(‖L‖₊ * ⟨c,hc.le⟩) : ℝ) < 1/2 := by
    rw [abs_one,one_mul]
    change ‖L‖ * c < 1/2
    unfold c
    rw [← div_eq_mul_inv,div_lt_iff₀ (by positivity)]
    linarith [norm_nonneg L]
  simpa only [one_smul] using small_separated hz ht

end Dust.Spectral
