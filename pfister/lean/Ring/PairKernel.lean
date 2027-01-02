import Ring.NormalKernel
noncomputable section
namespace Dust.Spectral
variable {a : ℝ} {n : ℕ}
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

lemma pair_motion (ha : 1 < a-1) (hn : a ≤ 2*n) (j k : ℤ) :
    let h : 1 < a := by linarith
    ∀ (x : frequency h j) (y : frequency h k) (t : ℝ) (u v : DiskVector h),
      (-((j:ℝ)^2)) • x.val + normalGravity ha hn y.val + t • (spinVectorZero h).val = u →
      normalGravity ha hn x.val - (k:ℝ)^2 • y.val = v →
      let z := freqGraph h j x + freqGraph h k y
      z.val.2 + normalGravity ha hn z.val.1 + t • (spinVectorZero h).val = u + v := by
  intro h x y t u v hu hv z
  change (-((j:ℝ)^2)) • x.val + (-((k:ℝ)^2)) • y.val +
    normalGravity ha hn (x.val + y.val) + t • (spinVectorZero h).val = u + v
  rw [map_add,← hu,← hv,neg_smul ((k:ℝ)^2)]
  abel

lemma pair_kernel (ha : 1 < a-2) (hn : a ≤ 2*n) (j k : ℤ) (hjk : j ≠ k) (hk : k ≠ 0) :
    let h : 1 < a := by linarith
    let b : 1 < a-1 := by linarith
    ∀ (x : frequency h j) (y : frequency h k) (t : ℝ),
      (-((j:ℝ)^2)) • x.val + normalGravity b hn y.val + t • (spinVectorZero h).val = 0 →
      normalGravity b hn x.val - (k:ℝ)^2 • y.val = 0 →
      (j ≠ 0 ∨ centerMap h x.val = 0) → x = 0 ∧ t = 0 ∧ y = 0 := by
  intro h b x y t hu hv hc
  have he := pair_motion b hn j k x y t 0 0 hu hv
  rw [zero_add] at he
  obtain ⟨ht,c,hh⟩ := normal_kernel ha hn (freqGraph h j x + freqGraph h k y) t he
  change x.val + y.val = c • horizontal h at hh
  let e : frequency h 0 := ⟨horizontal h,(frequency_iff _ _ _).mpr
    ⟨mirror_horizontal h,horizontal_wave h⟩⟩
  change x.val + y.val = c • e.val at hh
  have hy := congrArg (waveMap h k) hh
  rw [map_add,map_smul,freq_wave,freq_wave,freq_wave,ite_eq_right hjk.symm,
    ite_eq_left rfl,ite_eq_right hk,zero_add,smul_zero] at hy
  rw [hy,add_zero] at hh
  refine ⟨Subtype.ext ?_,ht,Subtype.ext hy⟩
  change x.val = 0
  rcases hc with hj|hc
  · have hx := congrArg (waveMap h j) hh
    rwa [map_smul,freq_wave,freq_wave,ite_eq_left rfl,ite_eq_right hj,smul_zero] at hx
  have hu' : centerMap h e.val = 1 := center_translation (fun _ hx => horizontal_apply h hx)
  rw [hh,map_smul,hu',smul_eq_mul,mul_one] at hc
  rw [hh,hc,zero_smul]

end Dust.Spectral
