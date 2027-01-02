import Ring.ModeSpace
noncomputable section
namespace Dust.Spectral
variable {a : ℝ} {n : ℕ}
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

def spinVectorZero (h : 1 < a) : frequency h 0 :=
  ⟨-clockDivide h (horizontal h),(frequency_iff h 0 _).mpr
    ⟨(mirrorDisk h).neg_mem (mirror_divide h _ (mirror_horizontal h)),by
      rw [map_neg,wave_divide,horizontal_wave]⟩⟩

lemma normal_output (ha : 1 < a-2) (hn : a ≤ 2*n) :
    let h : 1 < a := by linarith
    let b : 1 < a-1 := by linarith
    ∀ (z : motionGraph h) (t : ℝ),
      clockDivide h (symmetricOperator ha hn (z,t)).1.val =
      z.val.2 + normalGravity b hn z.val.1 + t • (spinVectorZero h).val := by
  intro h b z t
  change clockDivide h (clockTimes h z.val.2 + diskResult h (gravityMap b hn z.val.1) -
    t • horizontal h) = _ + t • (-clockDivide h (horizontal h))
  have hc (x : DiskVector h) : clockDivide h (clockTimes h x) = x :=
    (clockEquiv h).symm_apply_apply x
  rw [map_sub,map_add,hc,map_smul,smul_neg,sub_eq_add_neg,normal_apply]

lemma normal_kernel (ha : 1 < a-2) (hn : a ≤ 2*n) :
    let h : 1 < a := by linarith
    let b : 1 < a-1 := by linarith
    ∀ (z : motionGraph h) (t : ℝ),
      z.val.2 + normalGravity b hn z.val.1 + t • (spinVectorZero h).val = 0 →
      t = 0 ∧ ∃ c : ℝ, z.val.1 = c • horizontal h := by
  intro h b z t he
  let e : motionGraph h := ⟨(horizontal h,0),horizontal_graph ha⟩
  let L := symmetricOperator ha hn
  have hh : L (e,0) = (0,1) := by
    apply Prod.ext
    · apply Subtype.ext
      change clockTimes h 0 + diskResult h (gravityMap b hn (horizontal h)) -
        (0:ℝ) • horizontal h = 0
      rw [horizontal_gravity b hn,map_zero,zero_smul,sub_zero,zero_add]
      rfl
    exact center_translation (fun _ hx => horizontal_apply h hx)
  have hz : (L (z,t)).1 = 0 := by
    apply Subtype.ext
    apply (clockEquiv h).symm.injective
    change clockDivide h (symmetricOperator ha hn (z,t)).1.val = clockDivide h 0
    rw [normal_output,map_zero]
    exact he
  let c := (L (z,t)).2
  have hv : L (z,t) = L (c • (e,(0:ℝ))) := by
    rw [map_smul,hh]
    exact Prod.ext (by simp [hz]) (by simp [c])
  have hw := symmetric_injective ha hn hv
  have ht := congrArg Prod.snd hw
  exact ⟨by simpa using ht,c,congrArg (fun w => w.1.val.1) hw⟩

end Dust.Spectral
