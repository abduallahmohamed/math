import Ring.GravityCommute
import Ring.WaveMirror

noncomputable section
namespace Dust.Spectral
variable {a : ℝ} {n : ℕ}
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 2048

def normalGravity (ha : 1 < a-1) (hn : a ≤ 2*n) :
    let h : 1 < a := by linarith
    DiskVector h →L[ℝ] DiskVector h :=
  let h : 1 < a := by linarith
  (clockDivide h).comp ((outputMap h).comp (gravityMap ha hn))

lemma normal_apply (ha : 1 < a-1) (hn : a ≤ 2*n) (V : DiskVector (show 1<a by linarith)) :
    let h : 1 < a := by linarith
    normalGravity ha hn V = clockDivide h (diskResult h (gravityMap ha hn V)) := rfl

lemma normal_mirror (ha : 1 < a-1) (hn : a ≤ 2*n) (V : DiskVector (show 1<a by linarith)) :
    let h : 1 < a := by linarith
    Reflection h V → normalGravity ha hn V ∈ mirrorDisk h := by
  intro h hv
  exact mirror_divide h _ (mirror_gravity ha hn V hv)

lemma normal_commute (ha : 1 < a-1) (hn : a ≤ 2*n) (j : ℤ)
    (V : DiskVector (show 1<a by linarith)) :
    let h : 1 < a := by linarith
    Reflection h V → waveMap h j (normalGravity ha hn V) =
      normalGravity ha hn (waveMap h (2-j) V) := by
  intro h hv
  have he := gravity_commute ha hn (2-j) V hv
  rw [show 2-(2-j) = j by ring] at he
  rw [normal_apply,wave_divide,he,normal_apply]

end Dust.Spectral
