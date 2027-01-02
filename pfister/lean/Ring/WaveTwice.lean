import Ring.SymmetricOperator

noncomputable section
open Real Dust.Clock Dust.Finite Set
namespace Dust.Spectral
variable {a : ℝ}
set_option maxHeartbeats 600000

lemma wave_rotate (h : 1 < a) (k : ℤ) (V : DiskVector h)
    {x : XY} (hx : x ∈ closedRegion 2) (φ : ℝ) :
    asC (vectorValue h (waveDisk h k V) (turnXY φ x)) =
      asC (vectorValue h (waveDisk h k V) x) * circleMap 0 1 φ ^ k := by
  let f := fun θ => asC (vectorValue h V (turnXY θ x))
  have hp : Function.Periodic f (2*π) := by intro θ; simp [f,turnXY]
  have ht (θ : ℝ) : turnXY θ (turnXY φ x) = turnXY (θ+φ) x := by
    ext <;> simp [turnXY,Real.cos_add,Real.sin_add] <;> ring
  rw [wave_read h k V (diskTurn_inside φ hx),wave_read h k V hx]
  simp_rw [ht]
  exact waveAvg_shift k f hp φ

theorem wave_twice_disk (h : 1 < a) (j k : ℤ) (V : DiskVector h) :
    waveMap h j (waveMap h k V) = if j = k then waveMap h k V else 0 := by
  apply vectorValue_ext
  intro x hx
  suffices he : asC (vectorValue h (waveMap h j (waveMap h k V)) x) =
      asC (vectorValue h (if j = k then waveMap h k V else 0) x) by
    have hr := congrArg Complex.re he
    have hi := congrArg Complex.im he
    exact Prod.ext hr hi
  rw [waveMap_apply,waveMap_apply,wave_read h j _ hx]
  have ht (θ : ℝ) (z : ℂ) : circleMap 0 1 θ ^ (-j) * (z * circleMap 0 1 θ ^ k) =
      circleMap 0 1 θ ^ (k-j) * z := by
    rw [sub_eq_add_neg,zpow_add₀ (by simp)]
    ring
  simp_rw [wave_rotate h k V hx,ht]
  rw [intervalIntegral.integral_mul_const]
  by_cases hj : j = k
  · rw [ite_eq_left hj,hj,sub_self]
    simp only [zpow_zero,intervalIntegral.integral_const,sub_zero,Complex.real_smul,mul_one]
    exact inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (by positivity)) _
  have hp : Function.Periodic (fun θ => circleMap 0 1 θ ^ (k-j)) (2*π) := by
    intro θ
    simp only [periodic_circleMap 0 1 θ]
  have hv := hp.intervalIntegral_add_eq 0 (-π)
  rw [zero_add,show -π + 2*π = π by ring,unit_zpow_mean (by omega)] at hv
  rw [hv,ite_eq_right hj]
  apply Complex.ext <;> simp [asC,vectorValue,diskValue]

theorem wave_twice (ha : 1 < a-1) (j k : ℤ) (V : DiskVector (show 1<a by linarith)) :
    let h : 1<a := by linarith
    Reflection h V → waveMap h j (waveMap h k V) = if j = k then waveMap h k V else 0 := by
  intro h _
  exact wave_twice_disk h j k V

end Dust.Spectral
