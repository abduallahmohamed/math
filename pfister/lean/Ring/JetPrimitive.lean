import Ring.PrimitiveFamily
import Ring.JetRead

noncomputable section
open Set
namespace Dust.Spectral

private def jetOrigin : Icc (0:ℝ) 2 := ⟨0, le_rfl, by norm_num⟩

private def jetTail {N : ℕ} (u : JetData (N+1)) : JetData N := fun i => u i.succ

private def jetBase : Family (JetData 0) 0 where
  val u r := u 0 (projIcc 0 2 (by norm_num) r)
  cont := ((continuous_apply 0).comp continuous_fst).eval ((continuous_projIcc (h := show (0:ℝ) ≤ 2 by norm_num)).comp continuous_snd)
  diff u := by
    rw [Nat.cast_zero,contDiff_zero]
    exact (u 0).continuous.comp continuous_projIcc
  add _ _ _ := rfl
  scale _ _ _ := rfl

private def jetStep {N : ℕ} (F : Family (JetData N) N) : Family (JetData (N+1)) (N+1) where
  val u r := (F.primitive 0).val (jetTail u) r + u 0 jetOrigin
  cont := by
    have ht : Continuous (jetTail (N := N)) := continuous_pi fun i => continuous_apply i.succ
    exact ((F.primitive 0).cont.comp ((ht.comp continuous_fst).prodMk continuous_snd)).add
      (((continuous_apply 0).comp continuous_fst).eval continuous_const)
  diff u := ((F.primitive 0).diff (jetTail u)).add contDiff_const
  add u v r := by
    change (F.primitive 0).val (jetTail u + jetTail v) r + (u 0 jetOrigin + v 0 jetOrigin) = _
    rw [(F.primitive 0).add,add_add_add_comm]
  scale t u r := by
    change (F.primitive 0).val (t • jetTail u) r + t * u 0 jetOrigin = _
    rw [(F.primitive 0).scale,mul_add]

/-- Extend the highest derivative by clamping its argument to the interval,
then integrate back with each lower derivative's initial value. -/
def jetPrimitive : (N : ℕ) → Family (JetData N) N
  | 0 => jetBase
  | N+1 => jetStep (jetPrimitive N)

theorem jetPrimitive_eq (N : ℕ) (u : JetData N) (f : ℝ → ℝ) (hf : ContDiff ℝ N f)
    (hu : ∀ i r, u i r = iteratedDeriv i.val f r.val)
    (r : ℝ) (hr : r ∈ Icc (0:ℝ) 2) : (jetPrimitive N).val u r = f r := by
  induction N generalizing f r with
  | zero =>
    rw [jetPrimitive]
    change u 0 (projIcc 0 2 (by norm_num) r) = _
    rw [projIcc_of_mem _ hr,hu]
    simp
  | succ N ih =>
    rw [jetPrimitive]
    rw [Nat.cast_add,Nat.cast_one,contDiff_succ_iff_deriv] at hf
    have ht (i : Fin (N+1)) (s : Icc (0:ℝ) 2) :
        jetTail u i s = iteratedDeriv i.val (deriv f) s.val := by
      rw [jetTail,hu,Fin.val_succ,iteratedDeriv_succ']
    have he : (∫ s in (0:ℝ)..r, (jetPrimitive N).val (jetTail u) s) = f r - f 0 := by
      rw [← intervalIntegral.integral_deriv_eq_sub (fun s _ => hf.1 s)
        (hf.2.2.continuous.intervalIntegrable 0 r)]
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le hr.1] at hs
      exact ih (jetTail u) (deriv f) hf.2.2 ht s ⟨hs.1,hs.2.trans hr.2⟩
    change (∫ s in (0:ℝ)..r, (jetPrimitive N).val (jetTail u) s) + u 0 jetOrigin = _
    rw [he,hu]
    simp [jetOrigin]

end Dust.Spectral
