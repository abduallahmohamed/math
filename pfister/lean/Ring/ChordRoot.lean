import Ring.PairRoot
import Ring.MovedChord
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ContDiff BoundedContinuousFunction
namespace Dust.Spectral
set_option maxHeartbeats 1000000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def chordNorm (L : SpaceChange E) (v : E) : pairAmp :=
  ∑ k, (movedChord L v k)^2

lemma chordNorm_zero (L : SpaceChange E) : chordNorm L 0 = 1 := by
  ext p
  simp only [chordNorm,movedChord,map_zero,add_zero,sum_apply,pow_apply,
    baseChord_sq]
  rfl

theorem chord_smooth (L : SpaceChange E) (k : Fin 3) :
    ContDiff ℝ ∞ (fun v => movedChord L v k) :=
  contDiff_const.add (chordMap L k).contDiff

theorem chordNorm_smooth (L : SpaceChange E) : ContDiff ℝ ∞ (chordNorm L) :=
  ContDiff.sum fun k _ => (chord_smooth L k).pow 2

def chordVector (L : SpaceChange E) (v : E) (p : movingPair) : Space :=
  movedPoint L v p.1 - movedPoint L v (p.1-p.2.val)

lemma chordNorm_sqrt (L : SpaceChange E) (v : E) (p : movingPair) :
    Real.sqrt (chordNorm L v p) = radial (chordVector L v p) / radial p.2.val := by
  have hr := radial_pos_ne p.2.property
  have he (z : Space) : ∑ k, z k ^ 2 = radial z ^ 2 := by
    rw [Fin.sum_univ_three, radial, Real.sq_sqrt (by unfold radiusSq; positivity)]
    rfl
  simp only [chordNorm,sum_apply,pow_apply,movedChord_apply,div_pow,← Finset.sum_div]
  rw [he,← div_pow,Real.sqrt_sq (div_nonneg (radius_nn _) hr.le)]
  rfl

noncomputable def invChord (L : SpaceChange E) (v : E) : pairAmp :=
  pair_root.choose (chordNorm L v)

theorem invChord_smooth (L : SpaceChange E) : ContDiffAt ℝ ∞ (invChord L) 0 := by
  have h : ContDiffAt ℝ ∞ pair_root.choose (chordNorm L 0) := by
    rw [chordNorm_zero]
    exact pair_root.choose_spec.2.1
  exact h.comp 0 (chordNorm_smooth L).contDiffAt

theorem invChord_apply (L : SpaceChange E) :
    ∀ᶠ v in 𝓝 (0:E), ∀ p : movingPair,
      invChord L v p = radial p.2.val / radial (chordVector L v p) := by
  have ht : Tendsto (chordNorm L) (𝓝 0) (𝓝 1) := by
    rw [← chordNorm_zero L]
    exact (chordNorm_smooth L).continuous.continuousAt
  filter_upwards [ht.eventually pair_root.choose_spec.2.2] with v hv
  intro p
  rw [invChord,hv,chordNorm_sqrt,inv_div]

end Dust.Spectral
