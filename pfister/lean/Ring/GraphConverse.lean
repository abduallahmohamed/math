import Ring.MotionGraph

noncomputable section
open Dust.Clock Dust.Finite Real Set
namespace Dust.Spectral
variable {a : ℝ} {h : 1 < a}
set_option maxHeartbeats 600000

lemma pure_scale (ha : 1 < a-1) {k : ℤ} {c : ℝ}
    {X Y : DiskVector (show 1 < a by linarith)} :
    let h : 1 < a := by linarith
    PureMode h X k → PureMode h Y k →
    (∀ r ∈ Ioc (0:ℝ) 2, (amplitude h X r : ℂ) = c * (amplitude h Y r : ℂ)) →
    X = c • Y := by
  intro h hx hy he
  have hs (p : XY) : asC (vectorValue h (X - c • Y) p) =
      asC (vectorValue h X p) - c * asC (vectorValue h Y p) := by
    apply Complex.ext <;> simp [asC,vectorValue,diskValue]
  have hz (r : ℝ) (hr : r ∈ Ioc (0:ℝ) 2) (θ : ℝ) :
      (asC ∘ vectorValue h (X - c • Y)) (r*cos θ,r*sin θ) = 0 := by
    rw [Function.comp_apply,hs]
    have hp := hx r hr θ
    have hq := hy r hr θ
    simp only [Function.comp_apply] at hp hq
    rw [hp,hq,he r hr,mul_assoc,sub_self]
  have hf (r : ℝ) (hr : r ∈ Ioc (0:ℝ) 2) : amplitude h (X - c • Y) r = 0 := by
    simpa [amplitude,asC] using congrArg Complex.re (hz r hr 0)
  have hm : PureMode h (X - c • Y) 0 := by
    intro r hr θ
    rw [hz r hr θ,hf r hr]
    simp
  exact sub_eq_zero.mp (disk_zero (mode_constant ha _ hm hf (Or.inl rfl)))

theorem graph_converse (ha : 1 < a-2)
    {V W : DiskVector (show 1 < a by linarith)} :
    let h : 1 < a := by linarith
    Reflection h V → Reflection h W →
    (∀ r ∈ Ioc (0:ℝ) 2, deriv (deriv (lapValue h V r)) = lapValue h W r) →
    (V,W) ∈ motionGraph h := by
  intro h hv hw he
  refine ⟨hv,hw,fun k => ?_⟩
  change waveDisk h k W = (-((k:ℝ)^2)) • waveDisk h k V
  apply pure_scale (show 1 < a-1 by linarith) (wave_pure hw.sym_lap k) (wave_pure hv.sym_lap k)
  intro r hr
  have ht := waveAvg_accel (-k) _ (lap_periodic h V r) (smooth_laps ha V r hr)
  rw [he r hr,lap_average hw.sym_lap _ hr,lap_average hv.sym_lap _ hr] at ht
  simpa using ht

end Dust.Spectral
