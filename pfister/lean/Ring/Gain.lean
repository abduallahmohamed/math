import Ring.DivCurl
import Ring.LaplaceInv

noncomputable section
open TemperedDistribution MeasureTheory
open scoped SchwartzMap Real Laplacian LineDeriv

namespace Dust.Spectral
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem elliptic_gain {f : 𝓢'(E, ℂ)} (h0 : MemSobolev 0 2 f) (n : ℕ) (hd : MemSobolev ((n:ℝ)-2) 2 (Δ f)) :
    MemSobolev (n:ℝ) 2 f := by
  let c : ℂ := ((2 * π)^2 : ℝ)
  have hc : c ≠ 0 := by unfold c; positivity
  have hid : besselPotential E ℂ (-2) (Δ f) = c • (besselPotential E ℂ (-2) f - f) := by
    rw [bessel_laplacian]
    exact (Complex.coe_smul _ _).symm
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    have hp := ih (hd.mono (by push_cast; linarith))
    have hu : MemSobolev (↑(n+1 : ℕ)) 2 (besselPotential E ℂ (-2) f) := by
      rw [memSobolev_besselPotential_iff]
      exact hp.mono (by push_cast; linarith)
    have hv : MemSobolev (↑(n+1 : ℕ)) 2 (besselPotential E ℂ (-2) (Δ f)) := by
      rw [memSobolev_besselPotential_iff]
      exact hd.mono (by linarith)
    rw [hid] at hv
    have ht := hu.sub (hv.smul c⁻¹)
    rwa [inv_smul_smul₀ hc, sub_sub_cancel] at ht

/-- Constant-coefficient regularity for complex tempered distributions. -/
theorem div_curl_gain (n : ℕ) {f g : Field}
    (hf : MemSobolev 0 2 f) (hg : MemSobolev 0 2 g)
    (hd : MemSobolev ((n:ℝ)-1) 2 (divergence f g))
    (hc : MemSobolev ((n:ℝ)-1) 2 (curl f g)) :
    MemSobolev (n:ℝ) 2 f ∧ MemSobolev (n:ℝ) 2 g := by
  obtain ⟨hu,hv⟩ := div_curl f g
  constructor
  · apply elliptic_gain hf
    rw [← hu,show (n:ℝ)-2 = n-1-1 by ring]
    exact (hd.lineDerivOp (m := axes 0)).sub (hc.lineDerivOp (m := axes 1))
  · apply elliptic_gain hg
    rw [← hv,show (n:ℝ)-2 = n-1-1 by ring]
    exact (hd.lineDerivOp (m := axes 1)).add (hc.lineDerivOp (m := axes 0))

end Dust.Spectral
#print axioms Dust.Spectral.div_curl_gain
