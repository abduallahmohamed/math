import Ring.TransferFormula

noncomputable section
open Dust.Clock Dust.Finite Set
namespace Dust.Spectral
variable {a : ℝ} {n : ℕ}
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

def correction (ha : 1 < a-1) (hn : a ≤ 2*n) (j : ℤ) :
    let h : 1 < a := by linarith
    frequency h j →L[ℝ] frequency h j :=
  let A := freqTransfer ha hn (2-j) j rfl
  let B := freqTransfer ha hn j (2-j) (by ring)
  A.comp B - ContinuousLinearMap.id ℝ _

lemma compact_iff (ha : 1 < a-1) (hn : a ≤ 2*n) (j : ℤ) :
    PairCompact ha hn j ↔ IsCompactOperator (correction ha hn j) := Iff.rfl

theorem correction_formula (ha : 1 < a-1) (hn : a ≤ 2*n) (m : ℕ)
    {r : ℝ} (hr : r ∈ Ioc (0:ℝ) 2) :
    let h : 1 < a := by linarith
    ∀ X : frequency h (1-(m:ℤ)),
      let f := amplitude h X.val
      let w := normalizedWeight
      amplitude h (correction ha hn (1-(m:ℤ)) X).val r =
        outerMode w (fun s => innerMode w f m s - f s) m r - innerMode w f m r := by
  intro h X f w
  let Y := freqTransfer ha hn (1-(m:ℤ)) (1+(m:ℤ)) (by ring) X
  have hy (s : ℝ) (hs : s ∈ Ioc (0:ℝ) 2) :
      amplitude h Y.val s = innerMode w f m s - f s := transfer_low ha hn m hs X
  have he : outerMode w (amplitude h Y.val) m r =
      outerMode w (fun s => innerMode w f m s - f s) m r := by
    unfold outerMode
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hr.2] at hs
    dsimp only
    rw [hy s ⟨hr.1.trans_le hs.1,hs.2⟩]
  have hu : amplitude h (correction ha hn (1-(m:ℤ)) X).val r =
      amplitude h (normalGravity ha hn Y.val) r - f r := by
    change amplitude h (normalGravity ha hn Y.val - X.val) r = _
    simp [amplitude,vectorValue,diskValue,f]
  rw [hu,transfer_high ha hn m hr Y,hy r hr]
  change outerMode w (amplitude h Y.val) m r - _ - _ = _
  rw [he]
  ring

theorem correction_core (ha : 1 < a-1) (hn : a ≤ 2*n) (m : ℕ) :
    let h : 1 < a := by linarith
    ∀ X : frequency h (1-(m:ℤ)), ∃ c : ℝ, ∀ r : ℝ, 0 < r → r ≤ 1/3 →
      amplitude h (correction ha hn (1-(m:ℤ)) X).val r = r^m / r * c := by
  intro h X
  obtain ⟨c,hc⟩ := normalizedWeight_spec.1.pair_core (amplitude_cont ha X.val) m
  refine ⟨c,fun r hr hs => ?_⟩
  rw [correction_formula ha hn m (show r ∈ Ioc (0:ℝ) 2 from ⟨hr,by linarith⟩)]
  exact hc r hr hs

end Dust.Spectral
