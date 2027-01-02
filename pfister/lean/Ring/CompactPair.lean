import Ring.CorrectionMatch
noncomputable section
open Set
namespace Dust.Spectral
variable {n : ℕ}
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

theorem integer_compact (N m : ℕ) (ha : 1 < ((N+2:ℕ):ℝ)-1)
    (hn : ((N+2:ℕ):ℝ) ≤ 2*n) : PairCompact ha hn (1-(m:ℤ)) := by
  let h : 1 < ((N+2:ℕ):ℝ) := by linarith
  have hN : 1 < ((N+2:ℕ):ℝ)-N := by push_cast; linarith
  obtain ⟨J,hc,hj⟩ := jet_read h N hN
  obtain ⟨L,hl⟩ := polar_lift (s:=N+2) h (doublePrimitive N m) (1-(m:ℤ)) (double_zero N m)
  let j := 1-(m:ℤ)
  let P := (frequency h j).subtypeL.comp (coreFree ha hn j).subtypeL
  let C := annularCorrection ha hn j
  have he : (fun X => (C X).val) = (L ∘ J ∘ P) := by
    funext X
    apply vectorValue_ext
    intro x hx
    have hu := jetPrimitive_eq N (J X.val.val) (amplitude h X.val.val)
      (amplitude_diff h N hN X.val.val) (hj X.val.val)
    have hh := (correction_match ha hn N m X _ hu x hx).trans (hl _ x hx).symm
    have hre := congrArg Complex.re hh
    have him := congrArg Complex.im hh
    exact Prod.ext hre him
  have ht : IsCompactOperator (fun X => (C X).val) := by
    rw [he]
    exact (hc.comp_clm P).clm_comp L
  have hs : IsClosed (frequency h j : Set (DiskVector h)) :=
    (mirror_closed h).inter ((waveMap h j - ContinuousLinearMap.id ℝ (DiskVector h)).isClosed_ker)
  apply (annular_iff ha hn _).mpr
  exact ht.codRestrict (V:=frequency h j) (fun X => (C X).property) hs

end Dust.Spectral
