import Ring.SpaceChange
import Ring.PairCoords
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ContDiff BoundedContinuousFunction
namespace Dust.Spectral
set_option maxHeartbeats 1000000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def chordDelta (L : SpaceChange E) (k : Fin 3) (v : E) (p : movingPair) :=
  (L.u v p.1 k - L.u v (p.1 - p.2.val) k) / radial p.2.val

theorem chordDelta_bound (L : SpaceChange E) (k : Fin 3) (v : E) (p : movingPair) :
    ‖chordDelta L k v p‖ ≤ L.cost * ‖v‖ := by
  have h := (change_lip L v).dist_le_mul p.1 (p.1-p.2.val)
  rw [dist_eq_norm,dist_eq_norm,sub_sub_cancel] at h
  rw [chordDelta,norm_div,Real.norm_of_nonneg (radius_nn _),
    div_le_iff₀ (radial_pos_ne p.2.property)]
  exact ((norm_le_pi_norm (L.u v p.1 - L.u v (p.1-p.2.val)) k).trans h).trans
    (mul_le_mul_of_nonneg_left (space_norm_le_radial _) (mul_nonneg L.nonneg (norm_nonneg _)))

def chordMap (L : SpaceChange E) (k : Fin 3) : E →L[ℝ] pairAmp := by
  have hc (v : E) : Continuous (chordDelta L k v) := by
    have h := (continuous_apply k).comp (L.smooth v).continuous
    exact ((h.comp continuous_fst).sub
      (h.comp (continuous_fst.sub continuous_snd.subtypeVal))).div
      (radial_cont.comp continuous_snd.subtypeVal) (fun p => (radial_pos_ne p.2.property).ne')
  let T : E →ₗ[ℝ] pairAmp :=
    { toFun := fun v => BoundedContinuousFunction.ofNormedAddCommGroup
        _ (hc v) _ (chordDelta_bound L k v)
      map_add' := by
        intro v w
        ext p
        change chordDelta L k (v+w) p = chordDelta L k v p + chordDelta L k w p
        simp only [chordDelta,map_add,Pi.add_apply]
        ring
      map_smul' := by
        intro r v
        ext p
        change chordDelta L k (r • v) p = r * chordDelta L k v p
        simp only [chordDelta,map_smul,Pi.smul_apply,smul_eq_mul]
        ring }
  exact T.mkContinuous L.cost fun v => BoundedContinuousFunction.norm_ofNormedAddCommGroup_le
    (hc v) (mul_nonneg L.nonneg (norm_nonneg v)) (chordDelta_bound L k v)

def movedChord (L : SpaceChange E) (v : E) (k : Fin 3) := baseChord k + chordMap L k v

theorem movedChord_apply (L : SpaceChange E) (v : E) (k : Fin 3) (p : movingPair) :
    movedChord L v k p =
      (movedPoint L v p.1 - movedPoint L v (p.1-p.2.val)) k / radial p.2.val := by
  change baseChord k p + chordDelta L k v p = _
  simp only [baseChord_apply,chordDelta,movedPoint,Pi.sub_apply,Pi.add_apply]
  ring

end Dust.Spectral
