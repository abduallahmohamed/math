import Ring.WaveAverage
import Ring.WaveDisk

noncomputable section
open Real Dust.Clock Dust.Finite Set
open scoped ComplexConjugate
namespace Dust.Spectral
variable {a : ℝ}

def rawLap (h : 1 < a) (V : DiskVector h) (r θ : ℝ) :=
  asC (vectorValue h V (turnXY θ (r,0)))

def SymLap (h : 1 < a) (V : DiskVector h) :=
  ∀ r ∈ Ioc (0:ℝ) 2, ∀ θ : ℝ, rawLap h V r (-θ) = conj (rawLap h V r θ)

lemma raw_periodic (h : 1 < a) (V : DiskVector h) (r : ℝ) :
    Function.Periodic (rawLap h V r) (2*π) := by
  intro θ
  simp [rawLap,turnXY]

theorem wave_axis {h : 1 < a} {V : DiskVector h} (hs : SymLap h V) (k : ℤ)
    {r : ℝ} (hr : r ∈ Ioc (0:ℝ) 2) :
    waveAvg k (rawLap h V r) = (amplitude h (waveDisk h k V) r : ℂ) := by
  apply Complex.ext
  · have he := congrArg Complex.re (wave_read h k V (axis_mem hr)).symm
    exact he
  · exact waveAvg_real k (rawLap h V r) (raw_periodic h V r) (hs r hr)

theorem wave_pure {h : 1 < a} {V : DiskVector h} (hs : SymLap h V) (k : ℤ) :
    PureMode h (waveDisk h k V) k := by
  intro r hr φ
  have hm : (r*cos φ,r*sin φ) ∈ closedRegion 2 := by
    simpa [turnXY] using turned_mem hr φ
  rw [Function.comp_apply,wave_read h k V hm,← wave_axis hs k hr,
    ← waveAvg_shift k (rawLap h V r) (raw_periodic h V r) φ]
  simp only [waveAvg,rawLap,turn_polar]
  simp [turnXY]

end Dust.Spectral
#print axioms Dust.Spectral.raw_periodic
#print axioms Dust.Spectral.wave_axis
#print axioms Dust.Spectral.wave_pure
