import Ring.SolvedTube
import Ring.MirrorBranch
noncomputable section
open Dust.Finite Dust.Clock MeasureTheory Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 430000
variable {s ε : ℝ} {Y : XY → XY}

set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

abbrev StateAt (h : 1 < s) := motionGraph h × ℝ
def stateChart (h : 1 < s) (Y : XY → XY) (z : StateAt h) :=
  turnChart h Y ((0:ℝ),z) (fun y : ℝ × StateAt h => positionPart h y.2)

def FieldAt (h : 1 < s) (hs : 3/2 < s-1) (ε : ℝ) (Y : XY → XY) (z : StateAt h) : Prop :=
  ∃ v φ, SolvedTube hs 8 ε ((0:ℝ),z) (stateChart h Y z) Prod.fst (fun y => y.2.2) v φ

theorem field_at {h : 1 < s} (hs : 3/2 < s-1) (hs' : 1 < s-2)
    (hn : ∃ n : ℕ, s = n) (he : ε ∈ Ioc (0:ℝ) (1/24)) (hy : BaselineChart Y)
    {z : StateAt h} (ha : EqOn Y (vectorValue h (positionPart h z)) (closedRegion 2))
    (hp : 0 < z.2) : FieldAt h hs ε Y z := by
  unfold FieldAt stateChart
  refine solve_turn (x := ((0:ℝ),z)) (V := fun y : ℝ × StateAt h => positionPart h y.2)
    (δ := Prod.fst) (τ := fun y => y.2.2) le_rfl hs hs' hn he hy ?_ ha contDiffAt_fst rfl ?_ hp
  · exact (positionPart h).contDiff.contDiffAt.comp _ contDiffAt_snd
  · exact contDiffAt_snd.snd

theorem SolvedTube.finish {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {hs : 3/2 < s-1} {r : ℝ}
    {z : E} {W : ℝ × E → XY → XY} {τ : ℝ × E → ℝ} {N : E → F}
    {v : ℝ × E → Motion hs} {φ : ℝ × E → SourceArray hs r}
    (h : SolvedTube hs r ε ((0:ℝ),z) W Prod.fst τ v φ)
    (he : ε ∈ Ioc (0:ℝ) (1/24)) (hl : ContDiffAt ℝ ∞ τ (0,z)) (hp : 0 < τ (0,z))
    (hz : N z = 0) (hi : (fderiv ℝ N z).IsInvertible)
    (hm : TubeReduction ε z N W τ (fun y => branchMetric hs r (v y) (φ y))) :
    StationaryDustTorus := by
  obtain ⟨γ,hγ,hγc,hp'⟩ := hm.curve h.classical he.1
    ((hl.div_const ε).sqrt (div_pos hp he.1).ne') hp hz hi
  have ht : Tendsto γ (𝓝[>] 0) (𝓝 ((0:ℝ),z)) := by
    rw [← hγ]
    exact hγc.tendsto.mono_left nhdsWithin_le_nhds
  refine weighted_certificate (r := r) (u := v ∘ γ) (b := φ ∘ γ) (Y := W ∘ γ) (t := τ ∘ γ)
    hs he h.baseline ?_ ?_ ?_ ?_
  · exact (show Tendsto v (𝓝 ((0:ℝ),z)) (𝓝 0) from
      h.motion.2.1 ▸ h.motion.1.continuousAt.tendsto).comp ht
  · rw [Function.comp_apply,hγ]
    exact h.smooth.continuousAt.tendsto.comp ht
  · rw [Function.comp_apply,hγ]
    exact h.limit
  apply (hp'.and_eventually (ht.eventually h.law)).mono
  rintro d ⟨⟨heq,hreg,hmot⟩,hsol⟩
  change (γ d).1 = d at heq
  simp only [heq] at hsol
  exact ⟨hreg,hmot,hsol⟩

end Dust.Spectral.Spatial
