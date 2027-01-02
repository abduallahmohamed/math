import Ring.ShiftDeriv
noncomputable section
open scoped InnerProductSpace
namespace Dust.Spectral
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

lemma shift_partial_compat {r s : ℝ} (hr : 1 < r-1) (hs : 1 < s-1) (x y : Coeff)
    (he : ∀ p, sobolevEmbed (show 1 < r by linarith) x p =
      sobolevEmbed (show 1 < s by linarith) y p) (i : Fin 2) (p : Plane) :
    sobolevEmbed hr (partialOp r i x) p = sobolevEmbed hs (partialOp s i y) p := by
  have hd := embed_derivative hr x i p
  simp_rw [he] at hd
  exact hd.unique (embed_derivative hs y i p)

theorem planeShift_orders (k : ℕ) {r s : ℝ} (hr : 1 < r) (hs : 1 < s)
    (hle : s + k ≤ r) (x y : Coeff)
    (he : ∀ p, sobolevEmbed hr x p = sobolevEmbed hs y p) :
    ContDiff ℝ k (fun v => planeShift v y) := by
  induction k generalizing r x y with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact planeShift_strong y
  | succ k ih =>
    rw [Nat.cast_succ] at hle
    have hk : 0 ≤ (k:ℝ) := by positivity
    have ht : 1 < (s+1)-1 := by linarith
    have hu : 1 < r-1 := by linarith
    have ht' : 1 < s+1 := by linarith
    have hl : s+1 ≤ r := by linarith
    let z := (inclusion hl (x,0)).1
    have hz (p : Plane) : sobolevEmbed hr x p = sobolevEmbed ht' z p :=
      (lower_embed ht' hr hl (x,0) p).symm
    have hy : y = shiftLower (s+1) z := by
      apply sobolevEmbed_injective hs
      ext p : 1
      rw [← he,hz]
      have hh : (s+1)-1 = s := by ring
      have h := lower_embed ht ht' (by linarith) (z,0) p
      change sobolevEmbed ht (shiftLower (s+1) z) p = _ at h
      simp only [hh] at h
      exact h.symm
    rw [hy,Nat.cast_succ,contDiff_succ_iff_hasFDerivAt]
    refine ⟨shiftD (s+1) z,?_,planeShift_deriv ht z⟩
    have hd (i : Fin 2) : ContDiff ℝ k (fun v => planeShift v (partialOp (s+1) i z)) := by
      apply ih hu (by linarith) (partialOp r i x)
      intro p
      have h := shift_partial_compat hu ht x z hz i p
      simp only [show s+1-1 = s by ring] at h
      exact h
    let L := ContinuousLinearMap.smulRightL ℝ ℝ ℝ Plane Coeff
    exact ((L (innerSL ℝ (axes 0))).contDiff.comp (hd 0)).add
      ((L (innerSL ℝ (axes 1))).contDiff.comp (hd 1))
end Dust.Spectral
