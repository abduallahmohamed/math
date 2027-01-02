import Ring.SymmetricOperator

noncomputable section
open Dust.Clock Dust.Finite Real Set
open scoped ComplexConjugate
namespace Dust.Spectral
variable {a : ℝ} {n : ℕ}
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 2048

lemma rawLap_ext (ha : 1 < a-1)
    (V W : DiskVector (show 1 < a by linarith)) :
    let h : 1 < a := by linarith
    (∀ r ∈ Ioc (0:ℝ) 2, ∀ θ, rawLap h V r θ = rawLap h W r θ) → V = W := by
  intro h e
  have he (r : ℝ) (hr : r ∈ Ioc (0:ℝ) 2) (θ : ℝ) :
      asC (vectorValue h (V-W) (r*cos θ,r*sin θ)) = 0 := by
    have ht := sub_eq_zero.mpr (e r hr θ)
    have hv (x : XY) : asC (vectorValue h (V-W) x) =
        asC (vectorValue h V x) - asC (vectorValue h W x) := by
      apply Complex.ext <;> simp [asC,vectorValue,diskValue]
    rw [hv]
    simpa [rawLap,turnXY] using ht
  have hf (r : ℝ) (hr : r ∈ Ioc (0:ℝ) 2) : amplitude h (V-W) r = 0 := by
    simpa [amplitude,asC] using congrArg Complex.re (he r hr 0)
  have hp : PureMode h (V-W) 0 := by
    intro r hr θ
    rw [Function.comp_apply,he r hr θ,hf r hr]
    simp
  exact sub_eq_zero.mp (disk_zero (mode_constant ha _ hp hf (Or.inl rfl)))

theorem gravity_commute (ha : 1 < a-1) (hn : a ≤ 2*n) (k : ℤ)
    (V : DiskVector (show 1 < a by linarith)) :
    let h : 1 < a := by linarith
    Reflection h V → waveMap h (2-k) (diskResult h (gravityMap ha hn V)) =
      diskResult h (gravityMap ha hn (waveMap h k V)) := by
  intro h hv
  have hw : Reflection h (diskResult h (gravityMap ha hn V)) := mirror_gravity ha hn V hv
  rw [gravityMap_apply] at hw
  rw [waveMap_apply,waveMap_apply,gravityMap_apply,gravityMap_apply]
  let W := diskResult h (gravityLinear ha hn V)
  apply rawLap_ext ha
  intro r hr θ
  have he : gravityLap ha hn V r = lapValue h W r := by
    funext t
    exact sampleMap_apply h _ _
  have ht := gravity_turn ha hn (waveDisk h k V) hr θ (wave_pure hv.sym_lap k)
  rw [gravity_average ha hn k V hr,he,lap_average hw.sym_lap _ hr,
    show -(k-2) = 2-k by ring,sampleMap_apply] at ht
  have hc := congrArg (starRingEnd ℂ) ht
  rw [map_mul,map_zpow₀,← Complex.inv_eq_conj (z := circleMap 0 1 θ) (by simp),inv_zpow,
    ← zpow_neg,show -(k-2) = 2-k by ring,Complex.conj_ofReal,mul_comm (circleMap 0 1 θ ^ (2-k))] at hc
  have hp := wave_pure hw.sym_lap (2-k) r hr θ
  have hg (x : XY) : conj (encode x) = asC x := by
    apply Complex.ext <;> simp [encode,asC]
  rw [hg] at hc
  simpa [rawLap,turnXY] using hp.trans hc.symm

end Dust.Spectral
