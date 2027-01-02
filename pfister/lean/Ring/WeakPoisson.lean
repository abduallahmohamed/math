import Ring.WeakSource
import Ring.SmoothProbe
import Ring.RingSource
import Ring.CurlSource
import Ring.LogSource

noncomputable section
open MeasureTheory Set Real Filter Topology
namespace Dust.Finite
variable {L C k ε S : ℝ} {F G : Scalar} {f : ℝ × ℝ → ℝ}

def tested (F G : Scalar) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  F p.1 p.2 * fderiv ℝ f p (1,0) + G p.1 p.2 * fderiv ℝ f p (0,1)

theorem source_test (hL : 0 < L) (hc : 0 ≤ C) (h : Source L C k F G)
    (hf : ContDiff ℝ 1 f) (hz : ∀ t : ℝ, f (L*cos t,L*sin t) = 0) :
    IntegrableOn (tested F G f) (puncture L) ∧
      (∫ p in puncture L, tested F G f p) = -(2*π*(k*f (0,0))) := by
  obtain ⟨M,hm,g⟩ := smooth_probe hf hz
  exact weak_source hL hc hm h g

def weightX (ε S : ℝ) : Scalar := fun x z => (S+ε*x)*force ε S 1 0 x z
def weightZ (ε S : ℝ) : Scalar := fun x z => (S+ε*x)*force ε S 0 1 x z

theorem weak_poisson (hL : 0 < L) (he : 0 < ε) (hs : 1/2 ≤ S)
    (hr : ∀ x z, (x,z) ∈ puncture L → 1/2 ≤ S+ε*x ∧ S+ε*x ≤ 2)
    (hf : ContDiff ℝ 1 f) (hz : ∀ t : ℝ, f (L*cos t,L*sin t) = 0) :
    (∫ p in puncture L, tested (weightX ε S) (weightZ ε S) f p) = -(2*π*f (0,0)) ∧
    (∫ p in puncture L, tested (force ε S 0 1) (fun x z => -force ε S 1 0 x z) f p) = 0 := by
  constructor
  · have h := (source_test hL (by positivity) (ring_source he hs hr) hf hz).2
    rw [one_mul] at h
    exact h
  · simpa only [zero_mul,mul_zero,neg_zero] using
      (source_test hL (by positivity) (curl_source he hs hr) hf hz).2

theorem weak_log (hL : 0 < L) (hf : ContDiff ℝ 1 f) (hz : ∀ t : ℝ, f (L*cos t,L*sin t) = 0) :
    let U := fun x z : ℝ => x/(x^2+z^2)
    let V := fun x z : ℝ => z/(x^2+z^2)
    (∫ p in puncture L, tested U V f p) = -(2*π*f (0,0)) ∧
    (∫ p in puncture L, tested V (fun x z => -U x z) f p) = 0 := by
  constructor
  · simpa only [one_mul] using (source_test hL zero_le_one (log_source L) hf hz).2
  · simpa only [zero_mul,mul_zero,neg_zero] using
      (source_test hL zero_le_one (log_curl L) hf hz).2
end Dust.Finite
#print axioms Dust.Finite.weak_poisson
#print axioms Dust.Finite.weak_log
