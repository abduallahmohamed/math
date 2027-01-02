import Ring.TailMotion
import Ring.CenterLift

noncomputable section
namespace Dust.Spectral
variable {a : ℝ} {n : ℕ}
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

lemma adjust_center (ha : 1 < a-2) (hn : a ≤ 2*n) :
    let h : 1 < a := by linarith
    ∀ (Y : mirrorDisk h) (c : ℝ) z, (symmetricOperator ha hn z).1 = Y →
      ∃ w, symmetricOperator ha hn w = (Y,c) := by
  intro h Y c z hz
  obtain ⟨v,hv⟩ := center_lift ha hn
  refine ⟨z + (c - (symmetricOperator ha hn z).2) • v,?_⟩
  rw [map_add,map_smul,hv]
  exact Prod.ext (by simp [hz]) (by simp)

theorem tail_range (ha : 1 < a-2) (hn : a ≤ 2*n) :
    let h : 1 < a := by linarith
    ∃ S : Finset ℤ, 0 ∈ S ∧ (∀ k ∈ S, 2-k ∈ S) ∧
      ∀ (Y : mirrorDisk h) (c : ℝ), (∀ j ∈ S, waveMap h j Y.val = 0) →
      ∃ z, symmetricOperator ha hn z = (Y,c) := by
  intro h
  let b : 1 < a-1 := by linarith
  obtain ⟨S,h0,hp,hs⟩ := tail_motion b hn
  refine ⟨S,h0,hp,?_⟩
  intro Y c hy
  obtain ⟨z,hz⟩ := hs (clockDivide h Y.val) (mirror_divide h _ Y.property)
    (fun j hj => by rw [wave_divide,hy j hj,map_zero])
  apply adjust_center ha hn Y c (z,0)
  apply Subtype.ext
  change clockTimes h z.val.2 + diskResult h (gravityMap b hn z.val.1) -
      (0:ℝ) • horizontal h = Y.val
  have hc (x : DiskVector h) : clockTimes h (clockDivide h x) = x :=
    (clockEquiv h).apply_symm_apply x
  have he := congrArg (clockTimes h) hz
  rw [map_add,normal_apply,hc,hc] at he
  rw [zero_smul,sub_zero]
  exact he

end Dust.Spectral
