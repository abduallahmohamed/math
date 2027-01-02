import Ring.TurnDerivative
noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set MeasureTheory
open scoped NNReal
namespace Dust.Spectral
variable {a : ℝ} {n : ℕ}
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 2048

theorem gravity_turned (ha : 1 < a-1) (hn : a ≤ 2*n)
    (θ : ℝ) (V : DiskVector (show 1 < a by linarith)) {r : ℝ} (hr : r ∈ Ioc (0:ℝ) 2) :
    sampleMap (show 1 < a by linarith) (turnXY θ (r,0)) (gravityLinear ha hn V) =
      (circleMap 0 1 θ)⁻¹ * ∫ y, modeKernel normalizedWeight (turnInput θ (asC ∘ vectorValue (show 1 < a by linarith) V)) r y := by
  let h : 1 < a := by linarith
  let F := restrictedFlat ha hn (referenceCap ha)
  let P := fun t : ℝ => referenceInput ha + t • shiftInput ha V
  have hp : HasDerivAt P (shiftInput ha V) 0 := by
    simpa only [one_smul] using
      (((hasDerivAt_id' (0:ℝ)).smul_const (shiftInput ha V)).const_add (referenceInput ha))
  have hf : HasFDerivAt F (fderiv ℝ F (referenceInput ha)) (P 0) := by
    rw [show P 0 = referenceInput ha by simp [P]]
    exact ((reference_agrees ha hn).1.differentiableAt one_ne_zero).hasFDerivAt
  have hd := (sampleMap h (turnXY θ (r,0))).hasFDerivAt.comp_hasDerivAt 0 (hf.comp_hasDerivAt 0 hp)
  have hv : Continuous (vectorValue h V) :=
    (shape_c1 (lift_shape ha (V,diskDensity ha))).continuous
  obtain ⟨K,hz⟩ := vector_lip ha V
  have he := turned_deriv hr θ hv hz (F := fun t => diskResult h (F (P t))) (along_shape ha hn V)
  apply hd.unique
  simpa only [Function.comp_def,sampleMap_apply] using he


theorem gravity_turn (ha : 1 < a-1) (hn : a ≤ 2*n)
    (V : DiskVector (show 1 < a by linarith)) {k : ℤ} {r : ℝ} (hr : r ∈ Ioc (0:ℝ) 2)
    (θ : ℝ) :
    let h : 1 < a := by linarith
    PureMode h V k →
    sampleMap h (turnXY θ (r,0)) (gravityLinear ha hn V) =
      circleMap 0 1 θ ^ (k-2) * sampleMap h (r,0) (gravityLinear ha hn V) := by
  intro h hm
  rw [gravity_turned ha hn θ V hr,gravity_integral ha hn V hr]
  exact IsMode.turn_integral hm θ hr

lemma gravity_add (ha : 1 < a-1) (hn : a ≤ 2*n)
    (X Y : DiskVector (show 1 < a by linarith)) :
    gravityLinear ha hn (X+Y) = gravityLinear ha hn X + gravityLinear ha hn Y := by
  have he : shiftInput ha (X+Y) = shiftInput ha X + shiftInput ha Y := by
    change (X+Y,0) = ((X,0) : DiskParams ha) + ((Y,0) : DiskParams ha)
    simp
  unfold gravityLinear
  rw [he,map_add]

end Dust.Spectral
