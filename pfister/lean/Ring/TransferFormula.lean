import Ring.InverseCriterion

noncomputable section
open Dust.Clock Dust.Finite Set
namespace Dust.Spectral
variable {a : ℝ} {n : ℕ}
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

lemma freq_pure (h : 1 < a) (j : ℤ) (V : frequency h j) :
    PureMode h V.val j := by
  obtain ⟨hm,he⟩ := (frequency_iff h j _).mp V.property
  have hp : PureMode h (waveMap h j V.val) j := wave_pure hm.sym_lap j
  rwa [he] at hp

lemma normal_axis (ha : 1 < a-1) (hn : a ≤ 2*n) (V : DiskVector (show 1<a by linarith))
    {r : ℝ} (hr : r ∈ Ioc (0:ℝ) 2) (c : ℝ) :
    let h : 1 < a := by linarith
    sampleMap h (r,0) (gravityLinear ha hn V) = ((p normalizedWeight r*c : ℝ):ℂ) →
    amplitude h (normalGravity ha hn V) r = c := by
  intro h he
  rw [sampleMap_apply] at he
  have hf := congrArg Complex.re he
  simp only [encode,Complex.sub_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,
    Complex.ofReal_im,zero_mul,mul_zero,sub_zero] at hf
  have hs : speedSq (r,0) = p normalizedWeight r := by
    simp [speedSq,rad,Real.sqrt_sq hr.1.le]
  rw [amplitude,normal_apply,gravityMap_apply,clockDivide_apply h _ (axis_mem hr),
    Prod.smul_fst,smul_eq_mul,hf,hs,inv_mul_cancel_left₀ (normalizedWeight_spec.1.p_pos hr.1).ne']

theorem transfer_low (ha : 1 < a-1) (hn : a ≤ 2*n) (m : ℕ)
    {r : ℝ} (hr : r ∈ Ioc (0:ℝ) 2) :
    let h : 1 < a := by linarith
    ∀ X : frequency h (1-(m:ℤ)), amplitude h (normalGravity ha hn X.val) r =
      innerMode normalizedWeight (amplitude h X.val) m r - amplitude h X.val r := by
  intro h X
  apply normal_axis ha hn X.val hr
  obtain ⟨_,hl⟩ := vector_lip ha X.val
  rw [gravity_integral ha hn _ hr]
  exact normalizedWeight_spec.1.gravity_low (amplitude_cont ha X.val) m (freq_pure h _ X) hl hr

theorem transfer_high (ha : 1 < a-1) (hn : a ≤ 2*n) (m : ℕ)
    {r : ℝ} (hr : r ∈ Ioc (0:ℝ) 2) :
    let h : 1 < a := by linarith
    ∀ X : frequency h (1+(m:ℤ)), amplitude h (normalGravity ha hn X.val) r =
      outerMode normalizedWeight (amplitude h X.val) m r - amplitude h X.val r := by
  intro h X
  apply normal_axis ha hn X.val hr
  obtain ⟨_,hl⟩ := vector_lip ha X.val
  rw [gravity_integral ha hn _ hr]
  exact normalizedWeight_spec.1.gravity_high (amplitude_cont ha X.val) m (freq_pure h _ X) hl hr

end Dust.Spectral
