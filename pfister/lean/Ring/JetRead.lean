import Ring.AxisJet
import Ring.ContinuousRead
import Ring.JetCompact
import Ring.AnnularCorrection

noncomputable section
namespace Dust.Spectral
variable {a : ℝ}
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

abbrev JetData (N : ℕ) := Fin (N+1) → C(Set.Icc (0:ℝ) 2, ℝ)

theorem jet_read (h : 1 < a) (N : ℕ) (hN : 1 < a-N) :
    ∃ J : DiskVector h →L[ℝ] JetData N, IsCompactOperator J ∧
      ∀ V i r, J V i r = iteratedDeriv i.val (amplitude h V) r.val := by
  have hi (i : Fin (N+1)) : 1 < a-i.val := by
    have he : (i.val:ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    linarith
  choose L hL using fun i : Fin (N+1) => axis_deriv_rep h i.val (hi i)
  let R := fun r : Set.Icc (0:ℝ) 2 => Finite.xy.symm (r.val,0)
  have hr : Continuous R := Finite.xy.symm.continuous.comp
    (continuous_subtypeVal.prodMk continuous_const)
  let F := fun (i : Fin (N+1)) (r : Set.Icc (0:ℝ) 2) => (realAt (hi i) (R r)).comp (L i)
  have hf (i : Fin (N+1)) : Continuous (F i) :=
    ((continuous_realAt (hi i)).comp hr).clm_comp continuous_const
  obtain ⟨J,hj,he⟩ := jet_compact F hf
  exact ⟨J,hj,fun V i r => (he V i r).trans (hL i V r.val).symm⟩

end Dust.Spectral
