import Ring.FieldAt

noncomputable section
open Dust.Finite Dust.Clock
namespace Dust.Spectral
variable {s : ℝ} {h : 1 < s}
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

/-- Equality in the restriction bound determines the minimum-norm extension. -/
theorem extendH_unique (v : DiskH h) (u : Coeff)
    (hr : restrictH h u = v) (hn : ‖u‖ = ‖v‖) : u = extendH h v := by
  have hb := restrictH_bound h (u + extendH h v)
  rw [map_add,hr,restrict_extend,← two_smul ℝ v,norm_smul,Real.norm_of_nonneg
    (by norm_num : (0:ℝ) ≤ 2)] at hb
  have hp := parallelogram_law_with_norm ℝ u (extendH h v)
  rw [hn,extendH_norm] at hp
  have hs := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * ‖v‖) hb 2
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  nlinarith [norm_nonneg (u - extendH h v)]

private def flipLinear : XY ≃ₗ[ℝ] XY where
  toFun := verticalFlip
  invFun := verticalFlip
  left_inv x := by simp [verticalFlip]
  right_inv x := by simp [verticalFlip]
  map_add' x y := by simp [verticalFlip,add_comm]
  map_smul' t x := by simp [verticalFlip]

private def flipPlane : Plane ≃ₗᵢ[ℝ] Plane where
  toLinearEquiv := Finite.xy.toLinearEquiv.trans
    (flipLinear.trans Finite.xy.symm.toLinearEquiv)
  norm_map' p := by
    change ‖Finite.xy.symm (verticalFlip (Finite.xy p))‖ = _
    rw [← xy_rad_eq_norm,Finite.xy.apply_symm_apply,← xy_rad_eq_norm p]
    simp [rad,verticalFlip]

/-- Reflected disk values determine the reflected extensions everywhere. -/
theorem diskValue_flip {v w : DiskH h}
    (he : ∀ p ∈ closedRegion 2, diskValue h v (verticalFlip p) = diskValue h w p)
    (hn : ‖v‖ = ‖w‖) (p : XY) :
    diskValue h v (verticalFlip p) = diskValue h w p := by
  let u := planeTurn flipPlane (extendH h v)
  have hu : u ∈ realPlane h := by
    intro a
    unfold u
    rw [planeTurn_apply]
    exact v.val.property _
  have hf (a : XY) : realAt h (Finite.xy.symm a) u = diskValue h v (verticalFlip a) := by
    change (sobolevEmbed h (planeTurn flipPlane (extendH h v)) (Finite.xy.symm a)).re = _
    rw [planeTurn_apply]
    change (sobolevEmbed h (extendH h v)
      (Finite.xy.symm (verticalFlip (Finite.xy (Finite.xy.symm a))))).re = _
    rw [Finite.xy.apply_symm_apply]
    rfl
  have hr : restrictH h u = w := by
    apply diskValue_ext
    intro a ha
    rw [restrict_value h hu ha,hf,he a ha]
  have eq := extendH_unique w u hr ((planeTurn_norm _ _).trans ((extendH_norm h v).trans hn))
  rw [← hf,eq]
  rfl

theorem Reflection.global {V : DiskVector h} (hv : Reflection h V) (p : XY) :
    vectorValue h V (verticalFlip p) = verticalFlip (vectorValue h V p) := by
  apply Prod.ext
  · exact diskValue_flip (v := V.1) (w := V.1)
      (fun a ha => congrArg Prod.fst (hv a ha)) rfl p
  · have he : ∀ a ∈ closedRegion 2, diskValue h V.2 (verticalFlip a) = diskValue h (-V.2) a := by
      intro a ha
      rw [show diskValue h (-V.2) a = -diskValue h V.2 a by simp [diskValue]]
      exact congrArg Prod.snd (hv a ha)
    have hf := diskValue_flip he (norm_neg _).symm p
    rw [show diskValue h (-V.2) p = -diskValue h V.2 p by simp [diskValue]] at hf
    exact hf

def diskFlip (h : 1 < s) : DiskH h →L[ℝ] DiskH h :=
  (restrictH h).comp ((planeTurn flipPlane).comp (extendH h))

theorem diskFlip_apply (v : DiskH h) (p : XY) (hp : p ∈ closedRegion 2) :
    diskValue h (diskFlip h v) p = diskValue h v (verticalFlip p) := by
  have hu : planeTurn flipPlane (extendH h v) ∈ realPlane h := by
    intro a
    rw [planeTurn_apply]
    exact v.val.property _
  rw [diskFlip,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,restrict_value h hu hp]
  change (sobolevEmbed h (planeTurn flipPlane (extendH h v)) (Finite.xy.symm p)).re = _
  rw [planeTurn_apply]
  change (sobolevEmbed h (extendH h v)
    (Finite.xy.symm (verticalFlip (Finite.xy (Finite.xy.symm p))))).re = _
  rw [Finite.xy.apply_symm_apply]
  rfl

namespace Spatial

theorem stateChart_flip {Y : XY → XY} (hy : ∀ p, Y (verticalFlip p) = verticalFlip (Y p))
    (z : StateAt h) (q : ℝ × StateAt h) (p : XY) :
    stateChart h Y z q (verticalFlip p) = verticalFlip (stateChart h Y z q p) := by
  have hm : Reflection h (positionPart h q.2 - positionPart h z) :=
    (mirrorDisk h).sub_mem q.2.1.property.1 z.1.property.1
  have hc : diskCutoff (verticalFlip p) = diskCutoff p := by simp [diskCutoff,verticalFlip]
  change Y (verticalFlip p) + diskCutoff (verticalFlip p) •
    vectorValue h (positionPart h q.2 - positionPart h z) (verticalFlip p) =
    verticalFlip (Y p + diskCutoff p • vectorValue h (positionPart h q.2 - positionPart h z) p)
  rw [hy,hc,hm.global]
  simp [verticalFlip,add_comm]

end Spatial
end Dust.Spectral
