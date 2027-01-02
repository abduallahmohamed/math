import Ring.TurnChart
import Ring.TurnDirection
noncomputable section
open Dust.Finite Dust.Clock MeasureTheory Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 430000
variable {s ε : ℝ} {Y : XY → XY}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {h : 1 < s} {V : E → DiskVector h}

theorem turn_motion (hs : 3/2 < s) (hn : ∃ n : ℕ, s = n)
    (he : ε ∈ Ioc (0:ℝ) (1/24)) (hy : BaselineChart Y)
    (hv : ContDiffAt ℝ ∞ V x) :
    ∃ A : E → Vec, ContDiffAt ℝ ∞ A x ∧ ∀ y i (p : Domain),
      sobolevEmbed hs (A y i) p =
        (variation ε (turnChart h Y x V y - Y) (revolve ε (undo Y) p.ofLp) i : ℂ) := by
  choose χ hχ using turn_direction he hy
  choose T hT using fun i => turn_lift hs hn he hy (χ i)
  let U := fun (y : E) (i : Fin 3) => if i = 2 then (V y - V x).2 else (V y - V x).1
  refine ⟨fun y i => T i (extendH h (U y i)),contDiffAt_pi.mpr ?_,?_⟩
  · intro i
    have hd : ContDiffAt ℝ ∞ (fun y => U y i) x := by
      by_cases hi : i = 2
      · simp only [U,hi,↓reduceIte]
        exact (hv.sub contDiffAt_const).snd
      simp only [U,hi,↓reduceIte]
      exact (hv.sub contDiffAt_const).fst
    exact ((T i).comp (extendH h)).contDiff.contDiffAt.comp x hd
  intro y i p
  have ho (a : XY) (ha : 3 < rad a) : (turnChart h Y x V y - Y) a = 0 := by
    rw [Pi.sub_apply,turn_outer Y x V hy y a ha,hy.outside a ha,sub_zero]
  rw [hT i,hχ i _ ho]
  simp only [Pi.sub_apply,turnChart,add_sub_cancel_left,Prod.smul_snd,Prod.smul_fst,
    smul_eq_mul,Pi.mul_apply,vectorValue]
  by_cases hi : i = 2 <;> simp only [U,hi,↓reduceIte] <;> rfl

end Dust.Spectral.Spatial
