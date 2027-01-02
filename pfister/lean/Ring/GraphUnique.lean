import Ring.MotionGraph

noncomputable section
open Dust.Finite Dust.Clock Set Real
namespace Dust.Spectral
variable {a : ℝ} {h : 1 < a}

theorem graph_zero (ha : 1 < a-2) (z : motionGraph (show 1 < a by linarith))
    (hz : z.val.1 = 0) : z = 0 := by
  let h : 1 < a := by linarith
  have he (r : ℝ) (hr : r ∈ Ioc (0:ℝ) 2) (θ : ℝ) :
      asC (vectorValue h z.val.2 (r*cos θ,r*sin θ)) = 0 := by
    have ht := graph_laps ha z r hr
    have hu : lapValue h z.val.1 r = 0 := by
      rw [hz]
      funext φ
      simp [lapValue,encode,vectorValue,diskValue]
    rw [hu] at ht
    have hh := congrFun ht θ
    rw [lap_conj] at hh
    simpa [rawLap,turnXY] using hh.symm
  have hf (r : ℝ) (hr : r ∈ Ioc (0:ℝ) 2) : amplitude h z.val.2 r = 0 := by
    simpa [amplitude,asC] using congrArg Complex.re (he r hr 0)
  have hp : PureMode h z.val.2 0 := by
    intro r hr θ
    rw [Function.comp_apply,he r hr θ,hf r hr]
    simp
  exact Subtype.ext (Prod.ext hz (disk_zero (mode_constant (show 1 < a-1 by linarith) z.val.2 hp hf (Or.inl rfl))))

end Dust.Spectral
