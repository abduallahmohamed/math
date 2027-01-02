import Ring.FiniteGradient
import Ring.FiniteSource
import Ring.StateFamily
noncomputable section
open Dust.Finite Dust.Clock MeasureTheory Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 430000
variable {s ε : ℝ} {Y : XY → XY}

open Dust.RelMotion
set_option maxHeartbeats 1300000

theorem finite_motion {W : XY → XY} {B : Metric} {t : ℝ}
    (he : ε ∈ Ioc (0:ℝ) (1/24)) (hw : ChartOK W)
    (hd : ContDiff ℝ 1 (deform W)) (hp : ∀ p, rad p < 1 → 0 < areaAt W p)
    (ht : 0 ≤ t) (hl : SourceLaw 0 ε t W B) (hb : ClassicalSource B)
    (hc : ∃ C, 0 ≤ C ∧ DecaySource C B) (p : XY) (hmem : p ∈ closedRegion 2) :
    regularMotion 0 ε t W (poissonMetric B) p =
      speedSq p • turnAccel (deform W) p + ringField ε W p - (t/(radiusAt ε W p)^3,0) := by
  have heq : B = sourceLimit ε W := hl.trans (finite_source_zero he hw _ _)
  subst B
  obtain ⟨C,hC,hdec⟩ := hc
  have hg := finite_gradient he hw hd hp hC hdec
    ((hb.2.2 0 0).1.differentiable (by simp)) p
  have hr : 0 < radiusAt ε W p := finite_radius he hw
    ((Real.sqrt_le_iff.mpr ⟨by norm_num,show p.1^2+p.2^2 ≤ (2:ℝ)^2 from hmem⟩).trans
      (by norm_num : (2:ℝ) ≤ 3))
  unfold regularMotion
  dsimp only [trialMetric]
  rw [perturbed_zero,flat_inverse,(clock_initial hr _ _ _).2.2.1,force_zero _ _ _ he.1 hr ht,← hg]
  unfold limitMetric
  apply Prod.ext <;> simp only [Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add] <;> ring

end Dust.Spectral.Spatial
