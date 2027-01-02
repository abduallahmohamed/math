import Ring.GreenProjection
import Ring.NormalGravity
import Ring.SmallInverse
noncomputable section
namespace Dust.Spectral
variable {a : ℝ} {n : ℕ}
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

lemma green_graph (ha : 1 < a-1) (S : Finset ℤ) (h0 : 0 ∈ S)
    (W : DiskVector (show 1<a by linarith)) :
    let h : 1 < a := by linarith
    Reflection h W → (∀ j ∈ S, waveMap h j W = 0) → (diskGreen h S W,W) ∈ motionGraph h := by
  intro h hw hz
  refine ⟨green_mirror ha S W hw,hw,fun j => ?_⟩
  change waveMap h j W = (-((j:ℝ)^2)) • waveMap h j (diskGreen h S W)
  rw [wave_green]
  split
  next hj => rw [hz j hj,smul_zero]
  next hj =>
    have hn : j ≠ 0 := fun e => hj (e ▸ h0)
    have hn' : (j:ℝ) ≠ 0 := by exact_mod_cast hn
    rw [smul_smul,neg_mul_neg,mul_one_div,div_self (pow_ne_zero 2 hn'),one_smul]

theorem tail_motion (ha : 1 < a-1) (hn : a ≤ 2*n) :
    let h : 1 < a := by linarith
    ∃ S : Finset ℤ, 0 ∈ S ∧ (∀ k ∈ S, 2-k ∈ S) ∧
      ∀ Y : DiskVector h, Reflection h Y → (∀ j ∈ S, waveMap h j Y = 0) →
      ∃ z : motionGraph h, z.val.2 + normalGravity ha hn z.val.1 = Y := by
  intro h
  let B := normalGravity ha hn
  obtain ⟨S,h0,hp,hs⟩ := diskGreen_small h ‖B‖ (norm_nonneg B)
  refine ⟨S,h0,hp,?_⟩
  intro Y hy hz
  have hm (x : DiskVector h) (hx : x ∈ mirrorDisk h) :
      B (diskGreen h S x) ∈ mirrorDisk h :=
    normal_mirror ha hn _ (green_mirror ha S x hx)
  obtain ⟨W,hw,he⟩ := small_inverse (mirrorDisk h) B (diskGreen h S) hm hs Y hy
  have hv : Reflection h (diskGreen h S W) := green_mirror ha S W hw
  have hl (j : ℤ) (hj : j ∈ S) : waveMap h j W = 0 := by
    have ht := congrArg (waveMap h j) he
    unfold B at ht
    rw [map_add,normal_commute ha hn j _ hv,wave_green,ite_eq_left (hp j hj),
      map_zero,add_zero,hz j hj] at ht
    exact ht
  exact ⟨⟨_,green_graph ha S h0 W hw hl⟩,he⟩

end Dust.Spectral
