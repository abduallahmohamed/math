import Ring.ShellPlancherel
import Ring.ShellStretch
noncomputable section
open MeasureTheory FourierTransform TemperedDistribution
open scoped BoundedContinuousFunction ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 260000
variable {s : ℝ}

theorem stretch_bound (hs : 3/2 < s) {R : ℝ} (hr : 1 ≤ R) :
    ∃ T : Coeff →L[ℝ] Coeff, ‖T‖ ≤ R^2 ∧
      ∀ x (p : Domain), sobolevEmbed hs (T x) p = sobolevEmbed hs x (R⁻¹ • p) := by
  have hc : 0 < R⁻¹ := inv_pos.mpr (by linarith)
  obtain ⟨T,hT⟩ := dilation_exists hs _ hc
  refine ⟨T,T.opNorm_le_bound (sq_nonneg R) ?_,hT⟩
  intro x
  obtain ⟨a,ha,hx,hw⟩ := embed_witness hs x
  let b := fun p : Domain => (R^3 : ℝ) • a (R • p)
  have hb : Integrable b := by
    simpa only [inv_inv,b] using dilation_integrable _ hc ha
  have hB : MemLp (fun p : Domain => weight s p • b p) 2 volume := by
    simpa only [inv_inv,b] using dilation_bound (by linarith : 0 ≤ s) _ hc ha hw
  have he : 𝓕 (𝓕⁻ (freqField hb)) = freqField hb := fourier_fourierInv_eq _
  obtain ⟨z,hz⟩ := (frequency_norm (s := s) hb he).mpr hB
  have h : 𝓕 (represent s z) = freqField hb := by rw [(represented s z _).mpr hz,he]
  have eq : T x = z := by
    apply sobolevEmbed_injective hs
    apply BoundedContinuousFunction.ext
    intro p
    rw [hT,embed_of_frequency hs z hb h,embed_of_frequency hs x ha hx]
    simpa only [inv_inv,b] using (shell_inverse _ hc a p).symm
  rw [eq,← shell_plancherel hb h hB,← shell_plancherel ha hx hw]
  exact shell_stretch (by linarith) hr hw hB

end Dust.Spectral.Spatial
