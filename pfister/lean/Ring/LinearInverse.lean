import Ring.CompactPair
import Ring.InverseCriterion
noncomputable section
namespace Dust.Spectral
variable {n : ℕ}
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

lemma integer_pair_compact (s : ℕ) (hs : 4 ≤ s) (ha : 1 < (s:ℝ)-1)
    (hn : (s:ℝ) ≤ 2*n) (m : ℕ) : PairCompact ha hn (1-(m:ℤ)) := by
  obtain ⟨N,rfl⟩ : ∃ N, s=N+2 := ⟨s-2,by omega⟩
  exact integer_compact N m ha hn

/-- The centered operator with spin has a bounded inverse at every integer order
from four onward. The auxiliary cutoff order n can always be taken equal to s. -/
theorem linear_inverse (s : ℕ) (hs : 4 ≤ s) (hn : (s:ℝ) ≤ 2*n) :
    let h : 1 < (s:ℝ) := by exact_mod_cast (show 1 < s by omega)
    ∃ L : (motionGraph h × ℝ) ≃L[ℝ] (mirrorDisk h × ℝ),
      ∀ z, L z = symmetricOperator (show 1 < (s:ℝ)-2 by
        have : (4:ℝ) ≤ s := by exact_mod_cast hs
        linarith) hn z := by
  intro h
  have h4 : (4:ℝ) ≤ s := by exact_mod_cast hs
  have ha : 1 < (s:ℝ)-2 := by linarith
  obtain ⟨S,_,hj,he⟩ := inverse_criterion ha hn
  apply he
  intro j hm
  have hj' := hj j hm
  obtain ⟨m,rfl⟩ : ∃ m : ℕ, j = 1-(m:ℤ) := ⟨(1-j).toNat,by omega⟩
  exact integer_pair_compact s hs (by linarith) hn m

end Dust.Spectral
