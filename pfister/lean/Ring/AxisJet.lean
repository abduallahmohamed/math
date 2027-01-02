import Ring.DiskKernel
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

noncomputable section
namespace Dust.Spectral
variable {a : ℝ}
set_option maxHeartbeats 600000

lemma realAt_axis_deriv (h : 1 < a) (ha : 1 < a-1) (x : Coeff) (r : ℝ) :
    HasDerivAt (fun t : ℝ => realAt h (Finite.xy.symm (t,0)) x)
      (realAt ha (Finite.xy.symm (r,0)) (partialOp a 0 x)) r := by
  let p := Finite.xy.symm (r,0)
  have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) (embed_derivative ha x 0 p)
  have ht : HasDerivAt (fun t : ℝ => t-r) 1 r := (hasDerivAt_id' r).sub_const r
  have hu := (show HasDerivAt (fun t : ℝ => realAt h (p + t • axes 0) x)
      (realAt ha p (partialOp a 0 x)) (r-r) by rw [sub_self]; exact hd).comp (h := fun t : ℝ => t-r) r ht
  rw [mul_one] at hu
  have he (t : ℝ) : p + (t-r) • axes 0 = Finite.xy.symm (t,0) := by
    apply Finite.xy.injective
    rw [map_add,map_smul,xy_axes.1,Finite.xy.apply_symm_apply]
    rw [Finite.xy.apply_symm_apply]
    apply Prod.ext <;> simp
  simpa only [Function.comp_def,he] using hu

lemma realAt_order {b : ℝ} (ha : 1 < a) (hb : 1 < b) (e : a = b) (p : Plane) (x : Coeff) :
    realAt ha p x = realAt hb p x := by subst b; rfl

theorem axis_deriv_rep (h : 1 < a) (k : ℕ) (hk : 1 < a-k) :
    ∃ L : DiskVector h →L[ℝ] Coeff, ∀ V r,
      iteratedDeriv k (amplitude h V) r = realAt hk (Finite.xy.symm (r,0)) (L V) := by
  induction k with
  | zero =>
    refine ⟨(extendH h).comp (ContinuousLinearMap.fst ℝ (DiskH h) (DiskH h)),?_⟩
    intro V r
    rw [iteratedDeriv_zero,realAt_order hk h (by simp)]
    rfl
  | succ k ih =>
    have hk' : 1 < a-k := by push_cast at hk; linarith
    obtain ⟨L,hL⟩ := ih hk'
    refine ⟨(partialOp (a-k) 0).comp L,?_⟩
    intro V r
    rw [iteratedDeriv_succ, funext (hL V)]
    have he : a - ↑(k + 1) = a - k - 1 := by push_cast; ring
    have hh : 1 < a - k - 1 := he ▸ hk
    have hd := (realAt_axis_deriv hk' hh (L V) r).deriv
    rw [hd]
    simp only [ContinuousLinearMap.comp_apply]
    exact realAt_order hh hk he.symm _ _

theorem axis_jet (h : 1 < a) (N : ℕ) (hN : 1 < a-N) (k : ℕ) (hk : k ≤ N) :
    let hd : 1 < a-k := by linarith [Nat.cast_le (α := ℝ) |>.mpr hk]
    ∃ L : DiskVector h →L[ℝ] Coeff, ∀ V r,
      iteratedDeriv k (amplitude h V) r = realAt hd (Finite.xy.symm (r,0)) (L V) := by
  intro hd
  exact axis_deriv_rep h k hd

end Dust.Spectral
