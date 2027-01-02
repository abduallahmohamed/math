import Ring.SourceChange
noncomputable section
open Dust.Finite Dust.Clock MeasureTheory Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
variable {s : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
set_option maxHeartbeats 950000

private theorem moved_aux (P : E →L[ℝ] Vec)
    (f : Coeff → Space → ℝ)
    (h : ContDiff ℝ 2 (fun p : Coeff × Space => f p.1 p.2)) :
    ContDiff ℝ 2 (fun p : E × Space => p.2 + (fun i => f (P p.1 i) p.2 : Space)) := by
  refine contDiff_snd.add (g := fun p : E × Space => (fun i => f (P p.1 i) p.2 : Space)) ?_
  apply contDiff_pi.mpr
  intro i
  have hi := ((ContinuousLinearMap.proj i : Vec →L[ℝ] Coeff).comp P).contDiff (n := 2)
  exact h.comp ((hi.comp (contDiff_fst (F := Space))).prodMk contDiff_snd)

private theorem moved_eq (hs : 3/2 < s-1) :
    (fun p : Motion hs × Space => movedPoint (canonicalChart hs) p.1 p.2) =
      fun p => p.2 + (fun i => scalar (by linarith : 3/2 < s)
        ((Motion hs).subtypeL p.1 i) p.2 : Space) := by
  funext p i
  rfl

theorem moved_c2 (hs : 3/2 < s-1)
    (h : ContDiff ℝ 2 (fun p : Coeff × Space => scalar (show 3/2 < s by linarith) p.1 p.2)) :
    ContDiff ℝ 2 (fun p : Motion hs × Space => movedPoint (canonicalChart hs) p.1 p.2) := by
  rw [moved_eq hs]
  exact moved_aux (Motion hs).subtypeL (scalar (show 3/2 < s by linarith)) h

variable {t : ℝ} {hs : 3/2 < s-1} {ht : 3/2 < t-1} {x : E} {u : E → Motion hs}

theorem change_c2 {v : E → Motion ht}
    (hu : LocalMotion hs 8 x u) (hv : LocalMotion ht 8 x v)
    (ha : ContDiff ℝ 2 (fun p : Motion hs × Space => movedPoint (canonicalChart hs) p.1 p.2))
    (hb : ContDiff ℝ 2 (fun p : Motion ht × Space => movedPoint (canonicalChart ht) p.1 p.2))
    (p : Space) :
    ContDiffAt ℝ 2 (fun q : E × Space => chartChange hs ht (u q.1) (v q.1) q.2) (x,p) := by
  let G := fun q : E × Space => (u q.1,movedPoint (canonicalChart ht) (v q.1) q.2)
  have hu' : ContDiffAt ℝ 2 (fun q : E × Space => u q.1) (x,p) :=
    (hu.1.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).comp (x,p) contDiffAt_fst
  have hv' : ContDiffAt ℝ 2 (fun q : E × Space => v q.1) (x,p) :=
    (hv.1.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).comp (x,p) contDiffAt_fst
  have hb' := hb.contDiffAt.comp (x,p) (hv'.prodMk contDiffAt_snd)
  have hG : ContDiffAt ℝ 2 G (x,p) := hu'.prodMk hb'
  have h0 : G (x,p) = (0,p) := by simp [G,hu.2.1,hv.2.1,movedPoint]
  have hi := joint_inverse_c2 hs ha p
  rw [← h0] at hi
  exact hi.comp (x,p) hG

end Dust.Spectral.Spatial
