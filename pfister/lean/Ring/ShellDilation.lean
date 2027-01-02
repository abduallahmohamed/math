import Ring.ShellMeasure
import Ring.ShellFourier
import Ring.ShellWeight
noncomputable section
open MeasureTheory FourierTransform TemperedDistribution
open scoped BoundedContinuousFunction ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 120000
variable {s : ℝ}

theorem dilation_freq (hs : 3/2 < s) (b : Domain → ℂ) (hb : Integrable b)
    (hB : MemLp (fun p => weight s p • b p) 2 volume) :
    ∃ z, (sobolevEmbed hs z : Domain → ℂ) = 𝓕⁻ b := by
  have he : 𝓕 (𝓕⁻ (freqField hb)) = freqField hb := fourier_fourierInv_eq _
  obtain ⟨z,hz⟩ := (frequency_norm (s := s) hb he).mpr hB
  have h : 𝓕 (represent s z) = freqField hb := by rw [(represented s z _).mpr hz,he]
  exact ⟨z,embed_of_frequency hs z hb h⟩

theorem dilation_integrable (c : ℝ) (hc : 0 < c) {a : Domain → ℂ} (ha : Integrable a) :
    Integrable (fun p : Domain => (c⁻¹ ^ 3 : ℝ) • a (c⁻¹ • p)) := by
  have hi := (integrable_comp_smul_iff volume a (inv_ne_zero hc.ne')).mpr ha
  simp only [Complex.real_smul]
  exact hi.const_mul _

theorem dilation_bound (hs : 0 ≤ s) (c : ℝ) (hc : 0 < c) {a : Domain → ℂ}
    (ha : Integrable a) (hw : MemLp (fun p => weight s p • a p) 2 volume) :
    MemLp (fun p : Domain => weight s p • ((c⁻¹ ^ 3 : ℝ) • a (c⁻¹ • p))) 2 volume := by
  have hi := (integrable_comp_smul_iff volume a (inv_ne_zero hc.ne')).mpr ha
  apply dilation_mem hs c hc hi
  refine MemLp.ae_eq ?_ (shell_memLp c⁻¹ (inv_pos.mpr hc) hw)
  filter_upwards with p
  rfl

theorem dilation_point (hs : 3/2 < s) (c : ℝ) (hc : 0 < c) (x : Coeff) :
    ∃ z, ∀ p : Domain, sobolevEmbed hs z p = sobolevEmbed hs x (c • p) := by
  obtain ⟨a,ha,hx,hw⟩ := embed_witness hs x
  let b := fun p : Domain => (c⁻¹ ^ 3 : ℝ) • a (c⁻¹ • p)
  have hb := dilation_integrable c hc ha
  have hB := dilation_bound (by linarith : 0 ≤ s) c hc ha hw
  obtain ⟨z,hz⟩ := dilation_freq hs b hb hB
  refine ⟨z,fun p => ?_⟩
  rw [hz,embed_of_frequency hs x ha hx]
  exact shell_inverse c hc a p

theorem dilation_exists (hs : 3/2 < s) (c : ℝ) (hc : 0 < c) :
    ∃ T : Coeff →L[ℝ] Coeff, ∀ x (p : Domain), sobolevEmbed hs (T x) p =
      sobolevEmbed hs x (c • p) := by
  let g : C(Domain,Domain) := ⟨fun p => c • p, by fun_prop⟩
  let L : (Domain →ᵇ ℂ) →ₗ[ℝ] (Domain →ᵇ ℂ) :=
    { toFun := fun b => b.compContinuous g
      map_add' := by intros; ext; rfl
      map_smul' := by intros; ext; rfl }
  let A := L.mkContinuous 1 (fun b => by rw [one_mul]; exact b.norm_compContinuous_le g)
  suffices ∀ x, ∃ y, sobolevEmbed hs y = (A.comp (sobolevEmbed hs)) x by
    obtain ⟨T,hT⟩ := graph_lift _ (sobolevEmbed_injective hs) _ this
    exact ⟨T,fun x p => by rw [hT]; rfl⟩
  intro x
  obtain ⟨z,hz⟩ := dilation_point hs c hc x
  exact ⟨z,BoundedContinuousFunction.ext hz⟩

end Dust.Spectral.Spatial
