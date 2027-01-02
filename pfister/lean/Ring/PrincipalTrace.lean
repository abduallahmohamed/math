import Ring.GaugeSmooth
import Ring.PoissonRecover

noncomputable section
namespace Dust.Spectral

/-- Contraction of the stationary Cartesian second derivatives of a metric component. -/
def metricTraceD2 (g : Metric) (I : Tensor) (b c : Index) (x : Space) :=
  ∑ a, ∑ l, I a l * partialD a (partialD l (fun y => g y b c)) x

theorem traceD2_spatial (g : Metric) (I : Tensor) (b c : Index) (x : Space) :
    metricTraceD2 g I b c x = ∑ a : Fin 3, ∑ l : Fin 3,
      I a.succ l.succ * partialD a.succ (partialD l.succ (fun y => g y b c)) x := by
  have ht (f : Space → ℝ) : partialD 0 f = fun _ => 0 := by
    have h : spacePart (basis 0) = 0 := by
      ext i
      simp [spacePart, basis]
    funext y
    simp [partialD, h]
  have hz (a : Index) : partialD a (fun _ => 0) x = 0 := by simp [partialD]
  unfold metricTraceD2
  rw [Fin.sum_univ_succ]
  simp only [ht, mul_zero, Finset.sum_const_zero, zero_add]
  apply Finset.sum_congr rfl
  intro a _
  rw [Fin.sum_univ_succ, ht, hz, mul_zero, zero_add]

theorem traceD2_flat (g : Metric) (b c : Index) (x : Space) :
    metricTraceD2 g Dust.flat b c x = spaceLap (fun y => g y b c) x := by
  refine (traceD2_spatial g Dust.flat b c x).trans ?_
  simp [Dust.flat, spaceLap, ite_mul]

end Dust.Spectral
