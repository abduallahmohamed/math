import IntegralGap
import OrbitClass
import UpperGap
import UpperFamily
namespace IntegralGap
open Multiple Multiple.Valley
open scoped NumberTheorySymbols
variable {p n m z : ℕ}

theorem bounds {K : ℕ} (pp : p%24=1)
    (np : 0<n) (mp : 0<m) (zp : 0<z) (le : n≤m)
    (cop : p.Coprime (n*m))
    (eq : 4*n*m*(p*z)=p*(n*m+n*(p*z)+m*(p*z)))
    (ker : Kernel (Nat.gcd (Nat.gcd n m) (p*z)) K) :
    ∃ s y, 4*z=p*s+1 ∧ n*m=z*y ∧ n+m=y*s ∧
      J((K:ℤ) | p) = -1 ∧ 5≤K ∧
      ∀ R, R ∣ s →
        (∀ B, p+B=4*R → 0<B → K+4≤B) ∧
        (∀ c, 4*R+c=p → 6*K≤7*c+11 ∧
          (14*K≤15*c+31 ∨ (s=7*R ∧ y=K ∧ y%84=17 ∧ 7*c+11=6*K))) := by
  obtain ⟨s,y,line,nm,add,sm,fm,row,neg,kl,ky⟩ := prepare pp np mp zp le cop eq ker
  refine ⟨s,y,line,nm,add,neg,kl,?_⟩
  intro R div
  constructor
  · intro B offset bp
    exact UpperGap.kernelGap pp fm sm row div offset bp ker.1 ker.2.1 kl ky
  · intro c offset
    obtain ⟨gap,alt⟩ := kernelGap pp fm sm row div offset ker.1 ker.2.1 kl ky
    refine ⟨gap,?_⟩
    rcases alt with h|⟨h1,h2,h3,h4,_⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1,h2,h3,h4⟩

theorem unbounded (T : ℕ) :
    ∃ y>T, Nat.Prime y ∧ ∀ i : ℕ,
    let b := (y+4)/7
    let c := 6*b-5
    let x := (walk c y 1 b (12*i+1)).2
    let w := (walk c y b 1 (12*i+10)).2
    Marked (x+c) (x/4) y c ∧ Marked (w+c) (w/4) y c := by
  have unit : IsUnit ((17 : ℕ) : ZMod 84) := (ZMod.isUnit_iff_coprime 17 84).mpr (by decide)
  obtain ⟨y,gt,pr,m⟩ := Nat.forall_exists_prime_gt_and_eq_mod unit T
  have yh : y%84=17 := (ZMod.natCast_eq_natCast_iff y 17 84).mp m
  exact ⟨y,gt,pr,equality_family yh pr.squarefree⟩

#print axioms bounds
#print axioms unbounded
end IntegralGap
