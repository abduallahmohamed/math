import Ring.BranchLimits
import Ring.AutomaticGauge
noncomputable section
open Dust.Finite Filter Topology Set
namespace Dust.Spectral.Spatial
variable {s ε r : ℝ} {W : XY → XY}

theorem weighted_certificate (hs : 3/2 < s-1) (he : ε ∈ Ioc (0:ℝ) (1/24))
    (hw : BaselineChart W) {u : ℝ → Motion hs}
    {b : ℝ → Index → Index → weightedSource hs r} {Y : ℝ → XY → XY} {t : ℝ → ℝ}
    (hu : Tendsto u (𝓝[>] 0) (𝓝 0)) (hb : Tendsto b (𝓝[>] 0) (𝓝 (b 0)))
    (h0 : branchMetric hs r 0 (b 0) = sourceLimit ε W)
    (h : ∃ᶠ d in 𝓝[>] (0:ℝ), let B := branchMetric hs r (u d) (b d)
      SourceRegular (t d) (Y d) B ∧ MotionLaw d ε (t d) (Y d) (poissonMetric B) ∧
      SourceLaw d ε (t d) (Y d) B) : StationaryDustTorus := by
  obtain ⟨⟨C,hC,hd⟩,hl⟩ := branch_limits hs hu hb
  refine coupled_certificate (Y := Y) (s := t) (B := fun d => branchMetric hs r (u d) (b d))
    he hw hC ?_ hd h
  intro i x
  rw [← h0]
  have ha := (movingDensity_apply (canonicalChart hs)).self_of_nhds
    (amplitude hs r (b 0 i.succ i.succ)) x
  simp only [movedPoint,map_zero,Pi.zero_apply,add_zero] at ha
  unfold branchMetric
  rw [ha]
  exact hl x i.succ i.succ

end Dust.Spectral.Spatial
