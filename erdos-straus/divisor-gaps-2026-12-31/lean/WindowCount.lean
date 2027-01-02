import WindowOrbit
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card

namespace Window
namespace Count

variable {c H P a b X : ℤ}

def term (c H a b : ℤ) (n : ℕ) : ℤ := (path c H a b n).1

theorem step (c H a b : ℤ) (n : ℕ) :
    term c H a b (n+2)=other c H (term c H a b (n+1)) (term c H a b n) := rfl

theorem facts (h : conic c H P a b) (hp : 5≤H) (pp : 0<P) (ap : 0<a) (ab : a≤b)
    (n : ℕ) :
    0 < term c H a b n ∧ term c H a b n ≤ term c H a b (n+1) ∧
    conic c H P (term c H a b n) (term c H a b (n+1)) := by
  induction n with
  | zero => exact ⟨ap,ab,h⟩
  | succ n ih =>
    obtain ⟨u,v,g⟩ := ih
    have yp := lt_of_lt_of_le u v
    have exp := expand g hp pp yp v
    rw [← step] at exp
    exact ⟨yp,show term c H a b (n+1) ≤ term c H a b (n+2) by omega,(reflect (swap g) pp u).2⟩

/-- Six steps starting at a coordinate in the window take the same path
strictly past the other end, including when the first two coordinates are equal. -/
theorem separated (h : conic c H P a b) (hp : 5≤H) (pp : 0<P) (ap : 0<a) (ab : a≤b)
    (cx : -X≤c) {m n : ℕ} (sep : m+6≤n)
    (lo : X≤term c H a b m+c) : 2*X<term c H a b n+c := by
  have mono : Monotone (term c H a b) :=
    monotone_nat_of_le_succ fun k => (facts h hp pp ap ab k).2.1
  have big : 2*c < term c H a b (m+2) := by
    obtain ⟨u,v,g⟩ := facts h hp pp ap ab m
    have off := offset (swap g) hp pp (lt_of_lt_of_le u v)
    rw [step]
    unfold other
    nlinarith
  have grow (k : ℕ) : 3*term c H a b (k+1) < 2*term c H a b (k+2) := by
    obtain ⟨u,v,g⟩ := facts h hp pp ap ab k
    exact expand g hp pp (lt_of_lt_of_le u v) v
  have lower := mono (show m ≤ m+2 by omega)
  have upper := mono sep
  have r1 : 3*term c H a b (m+2) < 2*term c H a b (m+3) := grow (m+1)
  have r2 : 3*term c H a b (m+3) < 2*term c H a b (m+4) := grow (m+2)
  have r3 : 3*term c H a b (m+4) < 2*term c H a b (m+5) := grow (m+3)
  have r4 : 3*term c H a b (m+5) < 2*term c H a b (m+6) := grow (m+4)
  omega

theorem sameIndex (h : conic c H P a b) (hp : 5≤H) (pp : 0<P) (ap : 0<a) (ab : a≤b)
    (cx : -X≤c) {m n : ℕ}
    (lm : X≤term c H a b m+c) (um : term c H a b m+c≤2*X)
    (ln : X≤term c H a b n+c) (un : term c H a b n+c≤2*X)
    (eq : m%6=n%6) : m=n := by
  have q := separated h hp pp ap ab cx (m:=m) (n:=n)
  have r := separated h hp pp ap ab cx (m:=n) (n:=m)
  by_contra! bad
  rcases (show m+6≤n ∨ n+6≤m by omega) with mn|nm
  · exact (not_lt.mpr un) (q mn lm)
  exact (not_lt.mpr um) (r nm ln)

def start (c H a b : ℤ) (d : Bool) : ℤ := if d then other c H a b else b

def orient (d : Bool) (s : ℤ × ℤ) : ℤ × ℤ := if d then s.swap else s
def index (d : Bool) (n : ℕ) : ℕ := if d then n+1 else n

theorem first (c H a b : ℤ) (d : Bool) (n : ℕ) :
    (orient d (path c H a b n)).1=term c H a b (index d n) := by
  cases d <;> rfl

theorem witness {t : ℤ × ℤ}
    (hs : ∃ n, Replay c H a b t.1 t.2 n ∨ Replay c H a b t.2 t.1 n) :
    ∃ (d e : Bool) (n : ℕ), t=orient e (path c H a (start c H a b d) n) := by
  obtain ⟨n,(u|u)|(u|u)⟩ := hs
  · exact ⟨false,false,n, u.symm⟩
  · exact ⟨true,false,n, u.symm⟩
  · exact ⟨false,true,n, congrArg Prod.swap u.symm⟩
  · exact ⟨true,true,n, congrArg Prod.swap u.symm⟩

end Count
open Window.Count

theorem targetCount {c H P a b X : ℤ} (S : Finset (ℤ × ℤ)) (h : conic c H P a b)
    (hp : 5≤H) (pp : 0<P) (ap : 0<a) (ab : a≤b) (bot : b≤other c H a b) (cx : -X≤c)
    (hs : ∀ t ∈ S, X≤t.1+c ∧ t.1+c≤2*X ∧
      ∃ n, Replay c H a b t.1 t.2 n ∨ Replay c H a b t.2 t.1 n) : S.card ≤ 24 := by
  have w (t : S) := witness (hs t t.property).2.2
  choose d e n he using w
  let encode : S → Bool × Bool × Fin 6 := fun t =>
    (d t,e t,⟨index (e t) (n t)%6,by omega⟩)
  have inj : Function.Injective encode := by
    intro u v eq
    have ed : d u=d v := congrArg Prod.fst eq
    have ee : e u=e v := congrArg (fun x => x.2.1) eq
    have eq' : index (e u) (n u)%6=index (e v) (n v)%6 := congrArg (fun x => x.2.2.val) eq
    have b1 : a≤start c H a b (d v) := by unfold start; split <;> omega
    have b2 : conic c H P a (start c H a b (d v)) := by
      unfold start
      split
      · exact (reflect h pp (lt_of_lt_of_le ap ab)).2
      · exact h
    have win (t : S) : X≤term c H a (start c H a b (d t)) (index (e t) (n t))+c ∧
        term c H a (start c H a b (d t)) (index (e t) (n t))+c≤2*X := by
      rw [← first, ← he]
      exact ⟨(hs t t.property).1,(hs t t.property).2.1⟩
    have hu := win u
    rw [ed] at hu
    have ei := sameIndex b2 hp pp ap b1 cx hu.1 hu.2 (win v).1 (win v).2 eq'
    rw [ee] at ei
    have en : n u=n v := by unfold index at ei; split at ei <;> omega
    apply Subtype.ext
    rw [he u, he v, ed, ee, en]
  have bound := Fintype.card_le_of_injective encode inj
  simpa using bound

#print axioms targetCount
end Window
