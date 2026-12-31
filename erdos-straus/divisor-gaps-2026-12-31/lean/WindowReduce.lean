import RowData
import UpperGap
import IntegralGap

namespace Window
open Multiple.Valley
variable {a b k t u w y C : ℕ} {c : ℤ}

private theorem massBound (cp : 1≤C) (kp : 0<k) (up : 0<u) (wp : 0<w)
    (ab : a≤b) (tl : 5≤t) (prod : k*a*b=t*w^2+4)
    (sum : t*u*w≤a+b+C) (lo : 2*w≤k*a*u) : t*u*w≤30*C := by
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
  have mass : t*(u*w)^2 ≤ 2*(u*w)*C+4*((u*w)^2+1) := by
    nlinarith only [e,d,Nat.mul_le_mul_left (2*(u*w)) sum]
  have mp : 0<u*w := Nat.mul_pos up wp
  apply Nat.le_of_mul_le_mul_left _ mp
  nlinarith only [mass, Nat.mul_le_mul_right ((u*w)^2) tl, mp,
    Nat.mul_le_mul_left (u*w) cp]

private theorem splitSigned (cp : 1≤C) (ko : k%2=1) (up : 0<u)
    (ap : 0<a) (ab : a≤b) (tl : 5≤t) (ts : Squarefree t) (ey : y=t*u^2)
    (cm : c%8=5) (lower : -(C:ℤ)≤c) (upper : c≤C)
    (g : conic c ↑(k*y) ↑(4*y) a b)
    (bot : (b:ℤ)≤other c ↑(k*y) a b) :
    ∃ w : ℕ, ∃ neg : Bool, 0<t*u*w ∧ t*u*w≤30*C ∧ k*a*b=t*w^2+4 ∧
      (if neg then -(↑(t*u*w) : ℤ) else ↑(t*u*w)) - a - b = c := by
  have kp : 0<k := by omega
  have yp : 0<y := by rw [ey]; positivity
  let S := (a:ℤ)+b+c
  have e : S.natAbs^2 +4*y=k*y*a*b := by
    zify
    rw [sq_abs]
    unfold conic at g
    push_cast at g
    exact g
  have sp : 0<S.natAbs := by
    by_contra! bad
    have sz : S=0 := by omega
    dsimp [S] at sz
    rw [show S.natAbs=0 by omega] at e
    have prod : k*a*b=4 := by
      apply Nat.eq_of_mul_eq_mul_left yp
      nlinarith only [e]
    have h := Nat.le_mul_of_pos_left (a*b) kp
    rw [←mul_assoc,prod] at h
    have hab : a+b≤5 := by nlinarith
    rw [show a=1 by omega,show b=2 by omega,mul_one] at prod
    omega
  obtain ⟨w,wp,sw,prod⟩ := UpperGap.split ts (by omega) up ey sp e
  by_cases neg : S<0
  · refine ⟨w,true,by omega,?_,prod,?_⟩ <;> (try simp only [ite_true]) <;> unfold S at * <;> omega
  have lo : 2*w≤k*a*u := by
    have bound : 2*(t*u*w) ≤ k*y*a := by
      zify
      unfold other at bot
      push_cast at bot
      have eq : (↑(t*u*w):ℤ) = (a:ℤ)+b+c := by unfold S at *; omega
      push_cast at eq
      rw [eq]
      linarith
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by omega : 0<t) up)
    rw [ey] at bound
    nlinarith only [bound]
  refine ⟨w,false,by omega,massBound cp kp up wp ab tl prod ?_ lo,prod,?_⟩ <;>
    (try simp only [Bool.false_eq_true,ite_false]) <;> unfold S at * <;> omega

private theorem sortedDescent {H P x y : ℤ} (h : conic c H P x y) (hp : 5≤H)
    (pp : 0<P) (xp : 0<x) (yp : 0<y) :
    ∃ a b : ℕ, 0<a ∧ a≤b ∧ (b:ℤ)≤other c H a b ∧ conic c H P a b ∧
      ∃ n, Replay c H a b x y n ∨ Replay c H a b y x n := by
  rcases le_total x y with hxy|hyx
  · obtain ⟨a,b,ap,ab,bl,g,n,_,_,r⟩ := descend h hp pp xp hxy
    refine ⟨a.toNat,b.toNat,by omega,by omega,?_⟩
    rw [Int.toNat_of_nonneg (by omega : 0≤a),Int.toNat_of_nonneg (by omega : 0≤b)]
    exact ⟨bl,g,n,Or.inl r⟩
  · obtain ⟨a,b,ap,ab,bl,g,n,_,_,r⟩ := descend (swap h) hp pp yp hyx
    refine ⟨a.toNat,b.toNat,by omega,by omega,?_⟩
    rw [Int.toNat_of_nonneg (by omega : 0≤a),Int.toNat_of_nonneg (by omega : 0≤b)]
    exact ⟨bl,g,n,Or.inr r⟩

/-- Every marked row in the window yields a bounded seed together with its sign,
and the original adjacent pair occurs on an outward orbit of this seed. -/
theorem reduce {d : Counts.Data} {C : ℕ} (hd : Counts.Valid d) (cp : 1≤C)
    (lo : d.p≤4*d.R+C) (hi : 4*d.R≤d.p+C) :
    ∃ t u w k a b : ℕ, ∃ neg : Bool,
      0<t*u*w ∧ t*u*w≤30*C ∧ k*a*b=t*w^2+4 ∧ d.y=t*u^2 ∧ d.s=k*d.R ∧
      let c : ℤ := (if neg then -(↑(t*u*w) : ℤ) else ↑(t*u*w)) - a - b
      let H : ℤ := ↑(k*(t*u^2) : ℕ)
      let P : ℤ := ↑(4*(t*u^2) : ℕ)
      c=(d.p:ℤ)-4*d.R ∧ conic c H P a b ∧ 5≤H ∧ 0<P ∧ 0<(a:ℤ) ∧
      (a:ℤ)≤b ∧ (b:ℤ)≤other c H a b ∧
      ∃ n, Replay c H a b (4*d.R) (4*(d.n:ℤ)-d.p) n ∨
        Replay c H a b (4*(d.n:ℤ)-d.p) (4*d.R) n := by
  obtain ⟨K,ker⟩ := IntegralGap.existsKernel (Nat.gcd (Nat.gcd d.n d.m) (d.p*d.z))
  obtain ⟨s,y,line,nm,_,sm,_,row,_,kl,u,up,hy⟩ :=
    IntegralGap.prepare hd.pp hd.np (hd.np.trans_le hd.le) hd.zp hd.le hd.cop hd.eq ker
  have es : s=d.s := Nat.eq_of_mul_eq_mul_left (show 0<d.p from lt_trans (by decide) hd.big)
    (by have := hd.line; omega)
  have ey : y=d.y := Nat.eq_of_mul_eq_mul_left hd.zp (nm.symm.trans hd.nm)
  subst s y
  obtain ⟨t,et,ts,ey⟩ : ∃ t, (t=K ∨ t=2*K) ∧ Squarefree t ∧ d.y=t*u^2 := by
    rcases hy with h|h
    · exact ⟨K,Or.inl rfl,ker.2.1,h⟩
    exact ⟨2*K,Or.inr rfl,(Nat.squarefree_mul (Nat.coprime_two_left.mpr
      (Nat.odd_iff.mpr ker.1))).mpr ⟨Nat.squarefree_two,ker.2.1⟩,h⟩
  obtain ⟨k,hk⟩ := hd.div
  have oz : d.R%2=1 ∧ k%2=1 := by
    have os : d.s%2=1 := by omega
    rw [hk,Nat.mul_mod] at os
    rcases (show d.R%2=0 ∨ d.R%2=1 by omega) with hr|hr <;>
      rw [hr] at os <;> omega
  let c := (d.p:ℤ)-4*d.R
  have cm : c%8=5 := by have := hd.pp; unfold c; omega
  have fp := row.fp
  have init : conic c ↑(k*d.y) ↑(4*d.y : ℕ) (4*d.R) (4*(d.n:ℤ)-d.p) := by
    have g := row.base
    rw [hk] at g
    zify at g
    rw [Nat.cast_sub (by omega : d.p ≤ 4*d.n)] at g
    unfold conic c
    push_cast at *
    nlinarith only [g]
  have tl : 5≤t := by omega
  have yp : 5≤d.y := by rw [ey]; exact tl.trans (Nat.le_mul_of_pos_right t (by positivity))
  have hp : (5:ℤ)≤↑(k*d.y) := by
    exact_mod_cast yp.trans (Nat.le_mul_of_pos_left _ (by omega : 0<k))
  have pp : (0:ℤ)<↑(4*d.y : ℕ) := by omega
  obtain ⟨a,b,ap,ab,bot,g,rep⟩ := sortedDescent init hp pp (by have := hd.rp; omega) (by omega)
  obtain ⟨w,neg,wp,bd,prod,ec⟩ :=
    splitSigned cp oz.2 up ap ab tl ts ey cm (by unfold c; omega) (by unfold c; omega) g bot
  refine ⟨t,u,w,k,a,b,neg,wp,bd,prod,ey,hk.trans (mul_comm _ _),?_⟩
  dsimp only
  rw [← ey,ec]
  exact ⟨rfl,g,hp,pp,by omega,by omega,bot,rep⟩

#print axioms reduce
end Window
