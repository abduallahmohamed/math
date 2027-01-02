import Valley
import Mathlib.Tactic.IntervalCases
namespace Multiple.Valley
variable {a b c k t u w v m : ℕ}

/-- If a≤b, ab≤H and b≤H*U/D, split at a=D/U. -/
theorem cap {H U D : ℕ} (le : a≤b) (prod : a*b≤H) (bd : b*D≤H*U) :
    D*U*(a+b) ≤ H*U^2+D^2 := by
  rcases le_total (a*U) D with lo|hi
  · nlinarith only [Nat.mul_le_mul_right D lo,Nat.mul_le_mul_right U bd]
  have hb : D ≤ b*U := hi.trans (Nat.mul_le_mul_right U le)
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hb
  calc
    _ ≤ (a*U)*(b*U)+D^2 := by
      rw [show D*U*(a+b)=D*(a*U+b*U) by ring,hi,hj]
      nlinarith
    _ ≤ _ := by nlinarith only [Nat.mul_le_mul_right (U^2) prod]

theorem mass (kp : 0<k) (up : 0<u) (wp : 0<w) (ab : a≤b)
    (prod : k*a*b=t*w^2+4) (sum : a+b+c=t*u*w) (lo : 2*w≤k*a*u)
    (em : m=u*w) : t*m^2≤2*m*c+4*(m^2+1) := by
  have h : a*b≤t*w^2+4 := by
    rw [← prod,mul_assoc]
    exact Nat.le_mul_of_pos_left _ kp
  have hb : b*(2*w)≤(t*w^2+4)*u := by
    rw [← prod]
    nlinarith only [Nat.mul_le_mul_left b lo]
  have d := cap ab h hb
  have e : u^2+w^2 ≤ (u*w)^2+1 := by
    have us : 1≤u^2 := by nlinarith
    have ws : 1≤w^2 := by nlinarith
    obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le us
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le ws
    rw [mul_pow,hi,hj]; nlinarith
  rw [em]
  nlinarith only [e,d,congrArg (fun x => 2*(u*w)*x) sum]

theorem largeMass (vt : v≤t) (cp : c%8=5) (ms : 3≤m)
    (h : t*m^2≤2*m*c+4*(m^2+1)) : 14*v≤15*c+31 := by
  by_contra! bad
  have tp : 8≤t := by omega
  have d : 3*t≤2*c+13 := by
    by_contra! more
    have f : 3*m≤m^2 := by nlinarith
    nlinarith only [h,ms,Nat.mul_le_mul_left m (show 2*c+14≤3*t by omega),
      Nat.mul_le_mul_left (t-4) f, Nat.sub_mul t 4 (3*m),
      Nat.sub_mul t 4 (m^2),Nat.mul_le_mul_right (3*m) (show 4≤t by omega),
      Nat.mul_le_mul_right (m^2) (show 4≤t by omega)]
  omega

theorem twice (kp : k%2=1) (ap : 0<a) (ab : a≤b) (cp : c%8=5)
    (vt : v≤t) (even : t%2=0 → 2*v≤t) (ne : v≠8) (ne' : v≠9)
    (prod : k*a*b=t*w^2+4) (sum : a+b+c=t*u*w) (lo : 2*w≤k*a*u)
    (em : 2=u*w) (up : 0<u) (wp : 0<w)
    (h : t*2^2≤2*2*c+4*(2^2+1)) : 14*v≤15*c+31 := by
  by_cases e : t%2=0
  · have := even e; omega
  have uw : u=1 ∧ w=2 ∨ u=2 ∧ w=1 := by
    have hi := Nat.le_mul_of_pos_right u wp
    have hj := Nat.le_mul_of_pos_left w up
    have iu : u≤2 := by omega
    have iw : w≤2 := by omega
    interval_cases u <;> interval_cases w <;> norm_num at *
  rcases uw with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · norm_num at lo prod sum
    have ka : 5≤k*a := by
      by_contra! bad
      have hka : k*a=4 := by omega
      have lim := Nat.le_mul_of_pos_right k ap
      have lim' := Nat.le_mul_of_pos_left a (by omega : 0<k)
      have four : a=4 := by
        have lk : k≤4 := by omega
        interval_cases k <;> omega
      rw [hka] at prod
      omega
    have small : a*b≤t*4+4 := by
      rw [← prod,mul_assoc]
      exact Nat.le_mul_of_pos_left _ (by omega)
    have bound := cap (U:=1) (D:=5) ab small (by
      nlinarith only [prod,Nat.mul_le_mul_right b ka])
    have lim : 6*t≤5*c+29 := by omega
    by_cases big : 14≤t
    · omega
    rcases (show c=5 ∨ 13≤c by omega) with h5|h5 <;> omega
  · norm_num at sum prod
    have z := congrArg (·%2) prod
    rw [Nat.mul_mod, Nat.mul_mod k a,kp] at z
    rcases (show a%2=0 ∨ a%2=1 by omega) with ha|ha <;>
      rcases (show b%2=0 ∨ b%2=1 by omega) with hb|hb <;> rw [ha,hb] at z <;> omega

#print axioms cap
#print axioms mass
#print axioms largeMass
#print axioms twice
end Multiple.Valley
