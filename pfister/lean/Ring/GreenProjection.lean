import Ring.DiskGreen
import Ring.WaveTwice
import Ring.WaveMirror
noncomputable section
namespace Dust.Spectral
variable {a : ℝ}
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

lemma green_mirror (ha : 1 < a-1) (S : Finset ℤ) (V : DiskVector (show 1<a by linarith)) :
    let h : 1 < a := by linarith
    Reflection h V → diskGreen h S V ∈ mirrorDisk h := by
  intro h hv
  rw [diskGreen_apply]
  apply (mirror_closed h).mem_of_tendsto (green_series h S V).hasSum
  apply Filter.Eventually.of_forall
  intro s
  apply (mirrorDisk h).sum_mem
  intro k _
  exact (mirrorDisk h).smul_mem (-(1 / (k.val:ℝ)^2)) (wave_mirror ha k.val V hv)

lemma wave_green (h : 1 < a) (S : Finset ℤ) (V : DiskVector h) (j : ℤ) :
    waveMap h j (diskGreen h S V) =
      if j ∈ S then 0 else (-(1 / (j:ℝ)^2)) • waveMap h j V := by
  rw [diskGreen_apply,(waveMap h j).map_tsum (green_series h S V)]
  have hz (k : {k // k ∉ S}) (hne : j ≠ k.val) :
      waveMap h j (greenTerm h k.val V) = 0 := by
    rw [greenTerm,smul_apply,map_smul,wave_twice_disk,ite_eq_right hne,smul_zero]
  split
  next hj =>
    have he (k : {k // k ∉ S}) := hz k (fun e => k.property (e ▸ hj))
    simp only [he,tsum_zero]
  next hj =>
    rw [tsum_eq_single (⟨j,hj⟩ : {k // k ∉ S}) (fun k hk => hz k
      (fun e => hk (Subtype.ext e.symm)))]
    simp only [greenTerm,smul_apply,map_smul,wave_twice_disk,ite_true]

end Dust.Spectral
