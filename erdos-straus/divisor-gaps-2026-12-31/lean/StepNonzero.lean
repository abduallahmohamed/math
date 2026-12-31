import StepSparse
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-!
The nonvanishing step needs no extension field. If D^A u vanishes,
any multiplicity at least A but below p of a squarefree polynomial
automatically lifts to p. We apply this on both sides of the proposed
cancellation, then descend by a common p-th power.
-/
namespace Stepanov
open Polynomial
variable {p A B : ℕ} [Fact p.Prime]

private theorem liftOne {f : (ZMod p)[X]} (hs : Squarefree f)
    {k : ℕ} (hk : A ≤ k) (kl : k < p) {H : (ZMod p)[X]}
    (h : (derivative^[A]) (f ^ k * H) = 0) : f ∣ H := by
  induction A generalizing H k with
  | zero =>
    change f ^ k * H = 0 at h
    rw [(mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hs.ne_zero)]
    exact dvd_zero _
  | succ A ih =>
    cases k with
    | zero => omega
    | succ k =>
      have e : derivative (f^(k+1)*H) =
          f^k * (C (↑k + 1 : ZMod p) * (derivative f * H) + f * derivative H) := by
        rw [derivative_mul, derivative_pow_succ, pow_succ]
        ring
      rw [Function.iterate_succ_apply, e] at h
      have dvd := ih (by omega : A ≤ k) (by omega) h
      have d := (dvd_add_left (dvd_mul_right f (derivative H))).mp dvd
      have nz : (↑k + 1 : ZMod p) ≠ 0 := by
        rw [← Nat.cast_succ,ne_eq,ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt (by omega) kl
      have rem : f ∣ derivative f * H := by
        have u := dvd_mul_of_dvd_right d (C ((↑k + 1 : ZMod p)⁻¹))
        rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ nz, map_one, one_mul] at u
      have cop : IsCoprime f (derivative f) := PerfectField.separable_iff_squarefree.mpr hs
      exact cop.dvd_of_dvd_mul_left rem

private theorem liftFull {f u : (ZMod p)[X]} (hs : Squarefree f)
    (hu : (derivative^[A]) u = 0) {k : ℕ} (hk : A ≤ k) (kl : k ≤ p)
    (hd : f^k ∣ u) : f^p ∣ u := by
  suffices ∀ n, k ≤ n → n ≤ p → f^n ∣ u from this p kl le_rfl
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact fun _ => hd
  | succ n lo ih =>
    intro hi
    obtain ⟨H,he⟩ := ih (by omega)
    rw [he] at hu ⊢
    rw [pow_succ]
    exact mul_dvd_mul_left _ (liftOne hs (le_trans hk lo) (by omega) hu)

private theorem pullPow (f H : (ZMod p)[X]) (n : ℕ) :
    (derivative^[n]) (f^p*H) = f^p * (derivative^[n]) H := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply',derivative_mul,
        derivative_pow, ZMod.natCast_self, map_zero,zero_mul,zero_mul,zero_mul,zero_add]

private theorem noCancel (hp : 2*A+2 < p) (f : (ZMod p)[X])
    (hl : 0<f.natDegree) (hs : Squarefree f)
    (V : (ZMod p)[X]) (hv : (derivative^[A]) V = 0)
    (hw : (derivative^[A]) (f^((p-1)/2)*V) = 0) : V = 0 := by
  by_cases h : V = 0
  · exact h
  let q := (p-1)/2
  have hd : f^p ∣ f^q*V := liftFull hs hw (k:=q) (by unfold q; omega)
      (by unfold q; omega) (dvd_mul_right _ _)
  have ht : f^(p-q) ∣ V := by
    apply (mul_dvd_mul_iff_left (pow_ne_zero q hs.ne_zero)).mp
    rw [← pow_add,show q+(p-q)=p by unfold q; omega]
    exact hd
  obtain ⟨v,he⟩ := liftFull hs hv (by unfold q; omega : A ≤ p-q) (by omega) ht
  have hv' : (derivative^[A]) v = 0 := by
    rw [he,pullPow] at hv
    exact (mul_eq_zero.mp hv).resolve_left (pow_ne_zero _ hs.ne_zero)
  have hw' : (derivative^[A]) (f^q*v) = 0 := by
    rw [he,mul_left_comm,pullPow] at hw
    exact (mul_eq_zero.mp hw).resolve_left (pow_ne_zero _ hs.ne_zero)
  have hlt : v.natDegree < V.natDegree := by
    have vn : v ≠ 0 := by intro ve; rw [he,ve,mul_zero] at h; exact h rfl
    rw [he,natDegree_mul (pow_ne_zero _ hs.ne_zero) vn,natDegree_pow]
    exact Nat.lt_add_of_pos_left (Nat.mul_pos (by omega) hl)
  have e := noCancel hp f hl hs v hv' hw'
  rw [he,e,mul_zero]
termination_by V.natDegree

private theorem auxSplitNonzero (hp : 2*A+2 < p) (f : (ZMod p)[X])
    (hl : 0<f.natDegree) (hs : Squarefree f) (U V : (ZMod p)[X])
    (hu : (derivative^[A]) U = 0) (hv : (derivative^[A]) V = 0)
    (hn : U ≠ 0 ∨ V ≠ 0) : U + f^((p-1)/2)*V ≠ 0 := by
  intro h
  have eq := eq_neg_of_add_eq_zero_left h
  have neg (H : (ZMod p)[X]) (n : ℕ) : (derivative^[n]) (-H) = -((derivative^[n]) H) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply',map_neg]
  rw [eq,neg,neg_eq_zero] at hu
  have vz := noCancel hp f hl hs V hv hu
  rw [vz,mul_zero,neg_zero] at eq
  exact hn.elim (· eq) (· vz)

/-- Stepanov's two layers cannot cancel for a nonconstant squarefree input. -/
theorem nonzero (hp : 2*A+2 < p) (f : (ZMod p)[X]) (hl : 0<f.natDegree)
    (hs : Squarefree f) (a : Bool × Fin A × Fin B → ZMod p) (ha : a≠0) :
    aux f a ≠ 0 := by
  obtain ⟨U,V,e,hu,hv,hn⟩ := sparse hp f a ha
  rw [e]
  exact auxSplitNonzero hp f hl hs U V hu hv hn

#print axioms nonzero
end Stepanov
