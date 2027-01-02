import Paper
namespace Counts
structure Data where
  p : ℕ
  n : ℕ
  m : ℕ
  z : ℕ
  s : ℕ
  y : ℕ
  R : ℕ
deriving DecidableEq

structure Valid (d : Data) : Prop where
  big : 1 < d.p
  pp : d.p%24=1
  np : 0<d.n
  le : d.n≤d.m
  zp : 0<d.z
  cop : d.p.Coprime (d.n*d.m)
  eq : 4*d.n*d.m*(d.p*d.z)=d.p*(d.n*d.m+d.n*(d.p*d.z)+d.m*(d.p*d.z))
  line : 4*d.z=d.p*d.s+1
  nm : d.n*d.m=d.z*d.y
  add : d.n+d.m=d.y*d.s
  rp : 0<d.R
  div : d.R ∣ d.s

theorem Data.ext_choice {d e : Data} (hd:Valid d) (he:Valid e)
    (p:d.p=e.p) (R:d.R=e.R) (n:d.n=e.n) (s:d.s=e.s) (y:d.y=e.y) : d=e := by
  have add := hd.add
  have line := hd.line
  rw [p,s] at line
  rw [y,s] at add
  have m : d.m=e.m := by have := he.add; omega
  have z : d.z=e.z := by have := he.line; omega
  cases d; cases e; simp_all
end Counts
