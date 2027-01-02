import Ring.TailRange

noncomputable section
namespace Dust.Spectral
variable {a : ℝ} {n : ℕ}
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

def mirrorWave (ha : 1 < a-1) (k : ℤ) (Y : mirrorDisk (show 1<a by linarith)) :
    mirrorDisk (show 1<a by linarith) :=
  ⟨waveMap _ k Y.val,wave_mirror ha k Y.val Y.property⟩

lemma mirror_remainder (ha : 1 < a-1) (S : Finset ℤ) (Y : mirrorDisk (show 1<a by linarith))
    (j : ℤ) (hj : j ∈ S) :
    let h : 1 < a := by linarith
    waveMap h j (Y - ∑ k ∈ S, mirrorWave ha k Y).val = 0 := by
  intro h
  change waveMap h j (Y.val - (mirrorDisk h).subtype (∑ k ∈ S, mirrorWave ha k Y)) = 0
  rw [map_sub,map_sum,map_sum,Finset.sum_eq_single_of_mem j hj]
  · change waveMap h j Y.val - waveMap h j (waveMap h j Y.val) = 0
    rw [wave_twice_disk,ite_eq_left rfl,sub_self]
  intro k _ hk
  change waveMap h j (waveMap h k Y.val) = 0
  rw [wave_twice_disk,ite_eq_right (Ne.symm hk)]

theorem finite_reduction (ha : 1 < a-2) (hn : a ≤ 2*n) :
    let h : 1 < a := by linarith
    let b : 1 < a-1 := by linarith
    ∃ S : Finset ℤ, 0 ∈ S ∧ (∀ k ∈ S, 2-k ∈ S) ∧
      (Function.Surjective (symmetricOperator ha hn) ↔
       ∀ k ∈ S, ∀ Y : mirrorDisk h, ∃ z, symmetricOperator ha hn z = (mirrorWave b k Y,0)) := by
  intro h b
  obtain ⟨S,h0,hp,hs⟩ := tail_range ha hn
  refine ⟨S,h0,hp,fun H k _ Y => H _,?_⟩
  rintro H ⟨Y,c⟩
  let L := symmetricOperator ha hn
  let M := LinearMap.range L.toLinearMap
  have hm : (∑ k ∈ S, (mirrorWave b k Y,(0:ℝ))) ∈ M :=
    M.sum_mem (fun k hk => H k hk Y)
  have he : (∑ k ∈ S, (mirrorWave b k Y,(0:ℝ))) =
      (∑ k ∈ S, mirrorWave b k Y,(0:ℝ)) := by
    apply Prod.ext <;> simp [Prod.fst_sum,Prod.snd_sum]
  rw [he] at hm
  have ht : (Y - ∑ k ∈ S, mirrorWave b k Y,c) ∈ M :=
    hs _ c (mirror_remainder b S Y)
  have hw := M.add_mem ht hm
  rw [Prod.mk_add_mk,sub_add_cancel Y,add_zero c] at hw
  exact hw

end Dust.Spectral
