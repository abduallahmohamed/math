import Ring.TurnLift
import Ring.TubeRep
noncomputable section
open Dust.Finite Dust.Clock MeasureTheory Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 430000
variable {s ε : ℝ} {Y : XY → XY}


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {r : ℝ} {f : E → XY → ℝ}

theorem DiskFamily.patch (hs : 3/2 < s)
    (h : DiskFamily (show 1 < s by linarith) x f) (hr : 4 ≤ r)
    (hn : ∃ n : ℕ, s = n) (he : ε ∈ Ioc (0:ℝ) (1/24)) (hy : BaselineChart Y) :
    LabelPatch hs r x ε Y f := by
  obtain ⟨A,ha,hA⟩ := h
  obtain ⟨χ,hχ⟩ := trace_window
  obtain ⟨T,hT⟩ := turn_lift hs hn he hy χ
  let ht : 1 < s := by linarith
  let B := fun y => extendH ht (A y)
  let F := fun y p => χ.val p * (diskCutoff * turnScalar ht (B y)) (tubeLabel ε Y p)
  have hd : ContDiffAt ℝ ∞ (fun y => T (B y)) x :=
    (T.comp (extendH ht)).contDiff.contDiffAt.comp x ha
  have hf : LocalPatch hs 4 r x F := by
    apply compact_patch_order (by linarith) hd
    filter_upwards with y
    refine ⟨hT (B y),fun p hp => ?_⟩
    unfold F
    rw [χ.zero (x := p) (fun h => (hr.trans hp).not_gt h.2),zero_mul]
  refine ⟨F,hf.forget_weight (by linarith),?_⟩
  filter_upwards [hA] with y h
  intro p hp
  obtain ⟨hl,hu⟩ := tube_window_bounds he hy p hp
  have hz := (Real.sqrt_le_iff.mp hp).2
  unfold F
  rw [hχ _ hl hu,one_mul,Pi.mul_apply,diskCutoff_one (by linarith),one_mul]
  exact h _ hz

end Dust.Spectral.Spatial
