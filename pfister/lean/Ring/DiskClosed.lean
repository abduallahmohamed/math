import Ring.MotionGraph
import Mathlib.Analysis.Normed.Operator.Banach

noncomputable section
open Dust.Finite Filter Topology
namespace Dust.Spectral
variable {a : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
set_option maxHeartbeats 600000

/-- Pointwise continuity suffices for a linear family of disk representatives
when each member belongs to the same Sobolev space. -/
theorem disk_closed (h : 1 < a) (f : E → XY → XY)
    (hex : ∀ u, ∃ V : DiskVector h, ∀ x ∈ closedRegion 2, vectorValue h V x = f u x)
    (hc : ∀ x ∈ closedRegion 2, Continuous (fun u => f u x))
    (ha : ∀ u v x, f (u+v) x = f u x + f v x)
    (hs : ∀ (t : ℝ) u x, f (t • u) x = t • f u x) :
    ∃ L : E →L[ℝ] DiskVector h, ∀ u x, x ∈ closedRegion 2 → vectorValue h (L u) x = f u x := by
  choose V hv using hex
  let g : E →ₗ[ℝ] DiskVector h := {
    toFun := V
    map_add' := by
      intro u v
      apply vectorValue_ext
      intro x hx
      rw [hv _ x hx,ha,← hv u x hx,← hv v x hx]
      simp [vectorValue,diskValue]
    map_smul' := by
      intro t u
      apply vectorValue_ext
      intro x hx
      rw [hv _ x hx,hs,← hv u x hx]
      simp [vectorValue,diskValue] }
  have hg : Continuous g := by
    apply g.continuous_of_seq_closed_graph
    intro u x y hu hy
    apply vectorValue_ext
    intro p hp
    have ht := ((vector_eval_cont h p).tendsto y).comp hy
    have he : (fun v => vectorValue h v p) ∘ (g ∘ u) = (fun v => f v p) ∘ u :=
      funext (fun n => hv (u n) p hp)
    rw [he] at ht
    exact (tendsto_nhds_unique ht (((hc p hp).tendsto x).comp hu)).trans (hv x p hp).symm
  exact ⟨⟨g,hg⟩,hv⟩

end Dust.Spectral
