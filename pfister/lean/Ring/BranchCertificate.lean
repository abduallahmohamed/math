import Ring.FarContinuity
import Ring.RadialDecay
import Ring.CandidateStar
noncomputable section
open Dust.Finite Dust.Clock Dust.RelMotion Real Set Filter Topology
open scoped ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 1800000
variable {δ ε t : ℝ} {W V : XY → XY} {H : XY → Tensor} {f : Dust.Fields}

open MeasureTheory

theorem branch_certificate (he : ε ∈ Ioc (0:ℝ) (1/24)) (hw : BaselineChart W)
    {B U : ℝ → Metric} {Y : ℝ → XY → XY} {s : ℝ → ℝ} {C : ℝ}
    (hl : ∀ i : Fin 3, ∀ x, Tendsto (fun d => B d x i.succ i.succ)
      (𝓝[>] (0:ℝ)) (𝓝 (sourceLimit ε W x i.succ i.succ)))
    (hb : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ i : Fin 3,
      Continuous (fun x => B d x i.succ i.succ) ∧
      ∀ x, |B d x i.succ i.succ| ≤ C * (1 + Dust.radial x)⁻¹ ^ 4)
    (hs : ∃ᶠ d in 𝓝[>] (0:ℝ),
      TrialData d ε (s d) (Y d) (U d) ∧ MotionLaw d ε (s d) (Y d) (U d) ∧
      ReducedLaw (candidate d ε (s d) (Y d) (U d)) ∧
      (candidate d ε (s d) (Y d) (U d)).contracted = 0 ∧ FarExpansion (U d) (B d)) :
    StationaryDustTorus := by
  have hp := farMass_positive_dominated (B:=B) he hw (radial_decay.const_mul C)
    (hb.mono fun _ h i => (h i).1.aestronglyMeasurable)
    (hb.mono fun _ h i => Eventually.of_forall (h i).2) hl
  obtain ⟨d,⟨ht,hm,hr,hz,hf⟩,hmass⟩ := (hs.and_eventually hp).exists
  exact ht.exists_star hm hr hz hf hmass

end Dust.Spectral
