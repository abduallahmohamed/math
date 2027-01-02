import Ring.RadialInverse
import Ring.Schur
import Ring.HorizontalWave
noncomputable section
open Set
namespace Dust.Spectral
variable {a : ℝ} {n : ℕ}
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096

def frequency (h : 1 < a) (k : ℤ) : Submodule ℝ (DiskVector h) :=
  mirrorDisk h ⊓ LinearMap.ker ((waveMap h k) - ContinuousLinearMap.id ℝ (DiskVector h)).toLinearMap

lemma frequency_iff (h : 1 < a) (k : ℤ) (V : DiskVector h) :
    V ∈ frequency h k ↔ Reflection h V ∧ waveMap h k V = V := by
  change (Reflection h V ∧ waveMap h k V - V = 0) ↔ _
  rw [sub_eq_zero]

instance frequency_complete (h : 1 < a) (k : ℤ) : CompleteSpace (frequency h k) := by
  have hs : IsClosed (frequency h k : Set (DiskVector h)) :=
    (mirror_closed h).inter ((waveMap h k - ContinuousLinearMap.id ℝ (DiskVector h)).isClosed_ker)
  exact @IsClosed.completeSpace_coe _ _ _ _ hs

lemma freq_wave (h : 1 < a) {k : ℤ} (V : frequency h k) (j : ℤ) :
    waveMap h j V.val = if j = k then V.val else 0 := by
  have he := wave_twice_disk h j k V.val
  rw [((frequency_iff h k _).mp V.property).2] at he
  exact he

def freqGraph (h : 1 < a) (k : ℤ) (V : frequency h k) : motionGraph h :=
  ⟨(V.val,(-((k:ℝ)^2)) • V.val),by
    have hm := ((frequency_iff h k _).mp V.property).1
    refine ⟨hm,(mirrorDisk h).smul_mem _ hm,fun j => ?_⟩
    change waveMap h j ((-((k:ℝ)^2)) • V.val) = (-((j:ℝ)^2)) • waveMap h j V.val
    rw [map_smul,freq_wave]
    split
    next e => rw [e]
    next => simp⟩

def freqTransfer (ha : 1 < a-1) (hn : a ≤ 2*n) (j k : ℤ) (_e : 2-k = j) :
    let h : 1 < a := by linarith
    frequency h j →L[ℝ] frequency h k :=
  let h : 1 < a := by linarith
  ((normalGravity ha hn).comp (frequency h j).subtypeL).codRestrict (frequency h k) (by
    intro V
    obtain ⟨hm,hv⟩ := (frequency_iff h j _).mp V.property
    apply (frequency_iff h k _).mpr
    refine ⟨normal_mirror ha hn _ hm,?_⟩
    exact (normal_commute ha hn k V.val hm).trans (by rw [_e,hv]; rfl))

end Dust.Spectral
