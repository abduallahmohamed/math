import Ring.WavePure
import Ring.WaveD2

noncomputable section
open Real Dust.Finite Dust.Clock Set MeasureTheory
open scoped ComplexConjugate
namespace Dust.Spectral
variable {a : ℝ} {h : 1 < a} {r : ℝ}

lemma lap_conj (h : 1 < a) (V : DiskVector h) (r θ : ℝ) :
    lapValue h V r θ = conj (rawLap h V r θ) := by
  apply Complex.ext <;> simp [lapValue,rawLap,encode,asC]

lemma lap_periodic (h : 1 < a) (V : DiskVector h) (r : ℝ) :
    Function.Periodic (lapValue h V r) (2*π) := by
  intro θ
  rw [lap_conj,lap_conj,raw_periodic h V r θ]

lemma lap_average {V : DiskVector h} (hs : SymLap h V) (k : ℤ)
    (hr : r ∈ Ioc (0:ℝ) 2) :
    waveAvg k (lapValue h V r) = (amplitude h (waveDisk h (-k) V) r:ℂ) := by
  have he (θ : ℝ) : circleMap 0 1 θ ^ (-k) * lapValue h V r θ =
      conj (circleMap 0 1 θ ^ (- -k) * rawLap h V r θ) := by
    rw [lap_conj,map_mul,map_zpow₀,← Complex.inv_eq_conj (z := circleMap 0 1 θ) (by simp),inv_zpow,← zpow_neg]
    simp
  have hc := congrArg (starRingEnd ℂ) (wave_axis hs (-k) hr)
  rw [Complex.conj_ofReal] at hc
  rw [← hc]
  unfold waveAvg
  rw [map_mul,map_inv₀,Complex.conj_ofReal]
  simp_rw [he]
  rw [intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2*π),
      intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2*π),integral_conj]

lemma avg_mul (k : ℤ) (c : ℂ) (f : ℝ → ℂ) :
    waveAvg k (fun t => c * f t) = c * waveAvg k f := by
  unfold waveAvg
  simp_rw [mul_left_comm _ c (f _)]
  rw [intervalIntegral.integral_const_mul,mul_left_comm]

end Dust.Spectral
