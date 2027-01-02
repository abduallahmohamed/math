import ValleySeries
import Mathlib.Tactic.LinearCombination
namespace Window
variable {c H P x y : ℤ}

/-- The signed offset c is p-4R. -/
def conic (c H P x y : ℤ) : Prop := (x+y+c)^2 + P = H*x*y
def other (c H x y : ℤ) : ℤ := (H-2)*x-2*c-y
def energy (c H x : ℤ) : ℤ := (H-4)*x-2*c
def path (c H x y : ℤ) : ℕ → ℤ × ℤ
  | 0 => (x,y)
  | n+1 =>
    let s := path c H x y n
    (s.2,other c H s.2 s.1)

theorem swap (h : conic c H P x y) : conic c H P y x := by
  unfold conic at *
  nlinarith

theorem reflect (h : conic c H P x y) (pp : 0<P) (yp : 0<y) :
    0<other c H x y ∧ conic c H P x (other c H x y) := by
  unfold conic other at *
  constructor
  · by_contra! bad
    nlinarith only [h,pp,mul_nonpos_of_nonneg_of_nonpos yp.le bad,sq_nonneg (x+c)]
  · linear_combination h

theorem atBottom (h : conic c H P x y) (hp : 5≤H) (pp : 0<P) (xp : 0<x)
    (xy : x≤y) (bot : y≤other c H x y) : 1≤energy c H y := by
  have ex : 0≤energy c H x := by unfold other at bot; unfold energy; nlinarith
  have strict : 1≤energy c H x := by
    by_contra! low
    have e : energy c H x=0 := by omega
    unfold energy at e
    unfold other at bot
    have eq : y=x := by nlinarith
    have cp : 0≤c := by nlinarith
    unfold conic at h
    rw [eq] at h
    nlinarith [congrArg (·*x) e]
  unfold energy at *
  nlinarith

theorem growth (hp : 5≤H) (xy : x≤y) {n : ℤ} (np : 0≤n) (ny : n≤y) (en : n≤energy c H y) :
    n*2≤other c H y x ∧ n*2≤energy c H (other c H y x) := by
  have d : y+n≤other c H y x := by unfold energy at en; unfold other; linarith
  constructor
  · linarith
  · unfold energy at *
    have hmul := mul_nonneg (sub_nonneg.mpr hp) np
    nlinarith

def Replay (c H a b x y : ℤ) (n : ℕ) : Prop :=
  path c H a b n=(x,y) ∨ path c H a (other c H a b) n=(x,y)

/-- Recover the input by one of the two directed paths from a minimal pair. -/
theorem descend {x y : ℤ} (h : conic c H P x y) (hp : 5≤H) (pp : 0<P) (xp : 0<x)
    (xy : x≤y) :
    ∃ a b : ℤ, 0<a ∧ a≤b ∧ b≤other c H a b ∧ conic c H P a b ∧
    ∃ n : ℕ, (2:ℤ)^n≤y ∧ (2:ℤ)^n≤energy c H y ∧ Replay c H a b x y n := by
  by_cases bot : y≤other c H x y
  · exact ⟨x,y,xp,xy,bot,h,0,by simp; omega,by simpa using atBottom h hp pp xp xy bot,
      Or.inl rfl⟩
  let d := other c H x y
  obtain ⟨dp,hd⟩ := reflect h pp (by omega)
  change 0<d at dp
  change conic c H P x d at hd
  have db : d<y := lt_of_not_ge bot
  have rev : other c H x d=y := by unfold d other; ring
  by_cases xd : x≤d
  · have bd : d≤other c H x d := by omega
    have ed := atBottom hd hp pp xp xd bd
    have ey : energy c H d≤energy c H y := by unfold energy; nlinarith
    refine ⟨x,d,xp,xd,bd,hd,0,?_,?_,Or.inr ?_⟩
    · simp; omega
    · simpa using ed.trans ey
    · rw [rev]; rfl
  obtain ⟨a,b,ap,ab,bb,g,n,ny,en,r⟩ := descend (x:=d) (y:=x) (swap hd) hp pp dp (by omega)
  obtain ⟨u,v⟩ := growth (c:=c) (n:=(2:ℤ)^n) hp (show d≤x by omega) (by positivity) ny en
  rw [rev] at u v
  refine ⟨a,b,ap,ab,bb,g,n+1,by rwa [pow_succ],by rwa [pow_succ],?_⟩
  rcases r with e|e
  · left; rw [path,e]; exact Prod.ext rfl rev
  · right; rw [path,e]; exact Prod.ext rfl rev
termination_by (x+y).toNat
decreasing_by omega

#check descend
#print axioms swap
#print axioms reflect
#print axioms atBottom
#print axioms growth
#print axioms descend
end Window

namespace Window
variable {c H P x y : ℤ}

/-- A positive discriminant limits the offset at either coordinate. -/
theorem offset (h : conic c H P x y) (hp : 5 ≤ H) (pp : 0 < P) (xp : 0 < x) :
    4*c < (H-4)*x := by
  have d : ((H-2)*x-2*c-2*y)^2 + 4*P = H*x*((H-4)*x-4*c) := by
    unfold conic at h
    linear_combination 4*h
  by_contra! bad
  have hx : 0 < H*x := by positivity
  nlinarith only [d, pp, sq_nonneg ((H-2)*x-2*c-2*y),
    mul_nonpos_of_nonneg_of_nonpos hx.le (sub_nonpos.mpr bad)]

theorem expand (h : conic c H P x y) (hp : 5 ≤ H) (pp : 0 < P)
    (yp : 0 < y) (xy : x ≤ y) : 3*y < 2*other c H y x := by
  have d := offset (swap h) hp pp yp
  unfold other
  nlinarith
end Window
#print axioms Window.offset
#print axioms Window.expand
