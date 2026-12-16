import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace Class121

/-- An ordinary zero-error endpoint and a positive three-term solution,
    with the fraction equation cleared of denominators. -/
def Solved (p : ℤ) : Prop :=
  ∃ d q n h y z : ℤ, 0 < d ∧ 0 < q ∧ 0 < n ∧ 0 < h ∧ 0 < y ∧ 0 < z ∧
    d % 4 = 3 ∧ q % 4 = 3 ∧ 4*n=p+d ∧ 4*h=d*q-1 ∧ n^2 % h=0 ∧
    4*n*y*z = p*(y*z+n*z+n*y)

theorem cert (p d q n h k : ℤ) (hp : 0 < p) (hd : 0 < d) (hq : 0 < q)
    (hh : 0 < h) (hd4 : d%4=3) (hn : 4*n=p+d)
    (he : 4*h=d*q-1) (hk : n^2=h*k) : Solved p := by
  let m := q*n-h
  let y := q*k-n
  have hq4 : q%4=3 := by
    have ht : (d*q)%4=1 := by omega
    rw [Int.mul_emod d q,hd4] at ht
    omega
  have hn0 : 0 < n := by omega
  have hm : 4*m=p*q+1 := by
    unfold m
    nlinarith only [he,congrArg (fun t : ℤ => q*t) hn]
  have hm0 : 0 < m := by nlinarith [mul_pos hp hq]
  have hy : h*y=n*m := by
    unfold y m
    nlinarith only [congrArg (fun t : ℤ => q*t) hk]
  have hy0 : 0 < y := by
    by_contra! ht
    nlinarith only [hy,mul_nonpos_of_nonneg_of_nonpos hh.le ht,mul_pos hn0 hm0]
  have hm' : d*m-n=p*h := by
    nlinarith only [hn,congrArg (fun t : ℤ => d*t) hm,congrArg (fun t : ℤ => p*t) he]
  refine ⟨d,q,n,h,y,p*m,hd,hq,hn0,hh,hy0,mul_pos hp hm0,hd4,hq4,hn,he,
    Int.emod_eq_zero_of_dvd ⟨k,hk⟩,?_⟩
  nlinarith only [congrArg (fun t : ℤ => t*y*p*m) hn,
    congrArg (fun t : ℤ => t*y*p) hm',congrArg (fun t : ℤ => p^2*t) hy]


private theorem split (p b a : ℤ) (hp : 0 < p) (ha : p%840=121) (hb : p%13=b)
    (h1 : a%840=121) (h2 : a%13=b) (h3 : a<10920) :
    ∃ j : ℤ, 0 ≤ j ∧ p=a+10920*j := by
  have h4 : p-a = 840*(p/840-a/840) := by omega
  have h5 : p-a = 13*(p/13-a/13) := by omega
  let j := 5*(p/13-a/13) - 323*(p/840-a/840)
  have hp' : p=a+10920*j := by unfold j; linarith only [h4,h5]
  exact ⟨j,by omega,hp'⟩

private theorem case2 (p : ℤ) (hp : 0 < p) (ha : p%840=121) (hb : p%13=2) :
    Solved p := by
  obtain ⟨j,hj,hp'⟩ := split p 2 2641 hp ha hb (by decide) (by decide) (by decide)
  clear ha hb
  let u := j/6
  have hu : 0 ≤ u := by unfold u; omega
  have cases : j=6*u ∨ j=6*u+1 ∨ j=6*u+2 ∨ j=6*u+3 ∨ j=6*u+4 ∨ j=6*u+5 := by
    unfold u; omega
  rcases cases with he|he|he|he|he|he
  · let t := 13+315*u
    refine cert p 63 (279 + 13520*u + 163800*u^2) (52*t) (26*t^2) (104*t^0) hp (by decide)
      (by positivity) (by unfold t; positivity) (by decide) ?_ ?_ ?_
    · unfold t; omega
    · unfold t; ring
    · ring
  · let t := 170+819*u
    refine cert p 39 (279 + 1344*u) (20*t) (16*t^1) (25*t^1) hp (by decide)
      (by positivity) (by unfold t; positivity) (by decide) ?_ ?_ ?_
    · unfold t; omega
    · unfold t; ring
    · ring
  · let t := 118+315*u
    refine cert p 63 (15 + 40*u) (52*t) (2*t^1) (1352*t^1) hp (by decide)
      (by positivity) (by unfold t; positivity) (by decide) ?_ ?_ ?_
    · unfold t; omega
    · unfold t; ring
    · ring
  · let t := 443+819*u
    refine cert p 39 (727 + 1344*u) (20*t) (16*t^1) (25*t^1) hp (by decide)
      (by positivity) (by unfold t; positivity) (by decide) ?_ ?_ ?_
    · unfold t; omega
    · unfold t; ring
    · ring
  · let t := 99+140*u
    refine cert p 11 (383) (117*t) (1053*t^0) (13*t^2) hp (by decide)
      (by positivity) (by unfold t; positivity) (by decide) ?_ ?_ ?_
    · unfold t; omega
    · unfold t; ring
    · ring
  · let t := 716+819*u
    refine cert p 39 (1175 + 1344*u) (20*t) (16*t^1) (25*t^1) hp (by decide)
      (by positivity) (by unfold t; positivity) (by decide) ?_ ?_ ?_
    · unfold t; omega
    · unfold t; ring
    · ring

private theorem case5 (p : ℤ) (hp : 0 < p) (ha : p%840=121) (hb : p%13=5) :
    Solved p := by
  obtain ⟨j,hj,hp'⟩ := split p 5 4321 hp ha hb (by decide) (by decide) (by decide)
  clear ha hb
  let t := 218+546*j
  refine cert p 39 (559 + 1400*j) (5*t) (25*t^1) (1*t^1) hp (by decide)
    (by positivity) (by unfold t; positivity) (by decide) ?_ ?_ ?_
  · unfold t; omega
  · unfold t; ring
  · ring

private theorem case6 (p : ℤ) (hp : 0 < p) (ha : p%840=121) (hb : p%13=6) :
    Solved p := by
  obtain ⟨j,hj,hp'⟩ := split p 6 8521 hp ha hb (by decide) (by decide) (by decide)
  clear ha hb
  let t := 82+105*j
  refine cert p 7 (15) (26*t) (26*t^0) (26*t^2) hp (by decide)
    (by positivity) (by unfold t; positivity) (by decide) ?_ ?_ ?_
  · unfold t; omega
  · unfold t; ring
  · ring

private theorem case7 (p : ℤ) (hp : 0 < p) (ha : p%840=121) (hb : p%13=7) :
    Solved p := by
  obtain ⟨j,hj,hp'⟩ := split p 7 1801 hp ha hb (by decide) (by decide) (by decide)
  clear ha hb
  let t := 1+6*j
  refine cert p 19 (479) (455*t) (2275*t^0) (91*t^2) hp (by decide)
    (by positivity) (by unfold t; positivity) (by decide) ?_ ?_ ?_
  · unfold t; omega
  · unfold t; ring
  · ring

private theorem case8 (p : ℤ) (hp : 0 < p) (ha : p%840=121) (hb : p%13=8) :
    Solved p := by
  obtain ⟨j,hj,hp'⟩ := split p 8 6001 hp ha hb (by decide) (by decide) (by decide)
  clear ha hb
  let t := 302+546*j
  refine cert p 39 (31 + 56*j) (5*t) (1*t^1) (25*t^1) hp (by decide)
    (by positivity) (by unfold t; positivity) (by decide) ?_ ?_ ?_
  · unfold t; omega
  · unfold t; ring
  · ring

private theorem case11 (p : ℤ) (hp : 0 < p) (ha : p%840=121) (hb : p%13=11) :
    Solved p := by
  obtain ⟨j,hj,hp'⟩ := split p 11 7681 hp ha hb (by decide) (by decide) (by decide)
  clear ha hb
  let t := 74+105*j
  refine cert p 15 (7) (26*t) (26*t^0) (26*t^2) hp (by decide)
    (by positivity) (by unfold t; positivity) (by decide) ?_ ?_ ?_
  · unfold t; omega
  · unfold t; ring
  · ring

/-- The six nonzero nonsquare residues modulo 13. No primality assumption. -/
theorem nonsquare13 (p : ℤ) (hp : 0 < p) (ha : p%840=121)
    (hb : p%13=2 ∨ p%13=5 ∨ p%13=6 ∨ p%13=7 ∨ p%13=8 ∨ p%13=11) :
    Solved p := by
  rcases hb with h|h|h|h|h|h
  · exact case2 p hp ha h
  · exact case5 p hp ha h
  · exact case6 p hp ha h
  · exact case7 p hp ha h
  · exact case8 p hp ha h
  · exact case11 p hp ha h

#print axioms nonsquare13
end Class121
