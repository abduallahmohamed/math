import Ring.PairKernel
noncomputable section
namespace Dust.Spectral
variable {a : ℝ} {n : ℕ}
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

def PairCompact (ha : 1 < a-1) (hn : a ≤ 2*n) (j : ℤ) : Prop :=
  let A := freqTransfer ha hn (2-j) j rfl
  let B := freqTransfer ha hn j (2-j) (by ring)
  IsCompactOperator (fun x => A (B x) - x)

theorem pair_solve (ha : 1 < a-2) (hn : a ≤ 2*n) (j : ℤ) (hj : j ≤ 0) :
    let h : 1 < a := by linarith
    let b : 1 < a-1 := by linarith
    PairCompact b hn j →
    ∀ (u : frequency h j) (v : frequency h (2-j)),
      ∃ (z : motionGraph h) (t : ℝ),
       z.val.2 + normalGravity b hn z.val.1 + t • (spinVectorZero h).val = u.val + v.val := by
  intro h b hc u v
  by_cases h0 : j = 0
  · subst j
    let A := freqTransfer b hn 2 0 (by decide)
    let B := freqTransfer b hn 0 2 (by decide)
    let C := (centerMap h).comp (frequency h 0).subtypeL
    have hz : ∀ x y (t : ℝ), t • spinVectorZero h + A y = 0 →
        B x - (4:ℝ) • y = 0 → C x = 0 → x = 0 ∧ t = 0 ∧ y = 0 := by
      intro x y t hx hy he
      apply pair_kernel ha hn 0 2 (by decide) (by decide) x y t _ _ (Or.inr he)
      · rw [Int.cast_zero,zero_pow (by decide : 2 ≠ 0),neg_zero,zero_smul,zero_add,add_comm (normalGravity b hn y.val)]
        exact congrArg Subtype.val hx
      · rw [show ((↑(2:ℤ):ℝ)^2) = 4 by norm_num]
        exact congrArg Subtype.val hy
    obtain ⟨L,hL⟩ := Schur.augmented_pair A B (spinVectorZero h) C hc hz
    obtain ⟨⟨⟨x,t⟩,y⟩,he⟩ := L.surjective ((u,0),v)
    rw [hL] at he
    refine ⟨_,t,pair_motion b hn 0 2 x y t _ _ ?_ ?_⟩
    · rw [Int.cast_zero,zero_pow (by decide : 2 ≠ 0),neg_zero,zero_smul,zero_add,add_comm (normalGravity b hn y.val)]
      exact congrArg Subtype.val (Prod.mk.inj (Prod.mk.inj he).1).1
    · rw [show ((↑(2:ℤ):ℝ)^2) = 4 by norm_num]
      exact congrArg Subtype.val (Prod.mk.inj he).2
  let A := freqTransfer b hn (2-j) j rfl
  let B := freqTransfer b hn j (2-j) (by ring)
  have hj' : (j:ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
  have hz : ∀ x y, (-((j:ℝ)^2)) • x + A y = 0 → B x - (2-(j:ℝ))^2 • y = 0 →
      x = 0 ∧ y = 0 := by
    intro x y hx hy
    have he := pair_kernel ha hn j (2-j) (by omega) (by omega) x y 0
      (by rw [zero_smul,add_zero (_ : DiskVector h)]; exact congrArg Subtype.val hx)
      (by rw [Int.cast_sub,Int.cast_ofNat]; exact congrArg Subtype.val hy) (Or.inl h0)
    exact ⟨he.1,he.2.2⟩
  obtain ⟨L,hL⟩ := Schur.negative_pair A B _ hj' hc hz
  obtain ⟨⟨x,y⟩,he⟩ := L.surjective (u,v)
  rw [hL] at he
  refine ⟨_,0,pair_motion b hn j (2-j) x y 0 _ _ ?_ ?_⟩
  · rw [zero_smul,add_zero (_ : DiskVector h)]
    exact congrArg Subtype.val (Prod.mk.inj he).1
  · rw [Int.cast_sub,Int.cast_ofNat]
    exact congrArg Subtype.val (Prod.mk.inj he).2

end Dust.Spectral
