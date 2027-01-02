import EqualityRow
import Growth
namespace Counts
open Multiple Multiple.Valley
open scoped NumberTheorySymbols

def Bad (d : Data) := Valid d ∧ d.p.Prime ∧ ∃ c v, 4*d.R+c=d.p ∧
  Offset.Least d.p v ∧ 15*c+31<14*v

def Hit (d : Data) (b : ℕ) (j : ℤ) : Prop :=
  Valid d ∧ d.s=7*d.R ∧ Squarefree d.y ∧ d.y%84=17 ∧ b%12=3 ∧
    7*b=d.y+4 ∧ ∃ c i : ℕ, 6*b=c+5 ∧ 4*d.R+c=d.p ∧
    ((j=↑(12*i+2:ℕ) ∧ (walk c d.y 1 b (12*i+1)).2=4*d.R) ∨
     (j= -↑(12*i+10:ℕ) ∧ (walk c d.y b 1 (12*i+10)).2=4*d.R))

variable {d e : Data} {b : ℕ} {j : ℤ}

theorem encode (ok : EqualityRow d ∨ Bad d) : ∃ t : ℕ × ℤ, Hit d t.1 t.2 := by
  obtain ⟨h,K,c,ker,off,gap⟩ : ∃ (_ : Valid d) (K c : ℕ),
      IntegralGap.Kernel (Nat.gcd (Nat.gcd d.n d.m) (d.p*d.z)) K ∧
      4*d.R+c=d.p ∧ 6*K=7*c+11 := by
    rcases ok with ⟨h,K,c,ker,off,g⟩|⟨h,hp,c,v,off,lv,bad⟩
    · exact ⟨h,K,c,ker,off,g⟩
    obtain ⟨K,ker⟩ := IntegralGap.existsKernel (Nat.gcd (Nat.gcd d.n d.m) (d.p*d.z))
    obtain ⟨s,y,line,_,_,neg,kl,bd⟩ := IntegralGap.bounds h.pp h.np
      (h.np.trans_le h.le) h.zp h.le h.cop h.eq ker
    have he : s=d.s := Nat.eq_of_mul_eq_mul_left hp.pos (by have := h.line; omega)
    subst s
    have vk : v≤K := by
      by_contra! small
      have := Offset.below hp lv (by omega : 0<K) small
      omega
    rcases ((bd d.R h.div).2 c off).2 with g|g
    · omega
    exact ⟨h,K,c,ker,off,g.2.2.2.symm⟩
  obtain ⟨s,y,line,nm,_,sm,fm,row,_,kl,ky⟩ := IntegralGap.prepare h.pp h.np
    (h.np.trans_le h.le) h.zp h.le h.cop h.eq ker
  have he : s=d.s := Nat.eq_of_mul_eq_mul_left (by have := h.big; omega : 0<d.p)
    (by have := h.line; omega)
  have hy : y=d.y := Nat.eq_of_mul_eq_mul_left h.zp (nm.symm.trans h.nm)
  subst s y
  obtain ⟨hs,_,sf,ym,ec,i,hi⟩ := equality_necessary h.pp fm sm row h.div off
    ker.1 ker.2.1 kl ky gap
  let b := (d.y+4)/7
  have bm : b%12=3 := by unfold b; omega
  have ey : 7*b=d.y+4 := by unfold b; omega
  change c=6*b-5 at ec
  rcases hi with a|a
  · exact ⟨(b,↑(12*i+2:ℕ)),h,hs,sf,ym,bm,ey,c,i,by dsimp; omega,off,Or.inl ⟨rfl,a.1⟩⟩
  · exact ⟨(b,-↑(12*i+10:ℕ)),h,hs,sf,ym,bm,ey,c,i,by dsimp; omega,off,Or.inr ⟨rfl,a.1⟩⟩

theorem Hit.growth (h : Hit d b j) : 3≤b ∧ b^j.natAbs≤d.p := by
  obtain ⟨_,_,_,_,bm,ey,c,i,ec,off,h⟩ := h
  have v := equalityGrowth (by omega) ey ec i
  rcases h with ⟨rfl,h⟩|⟨rfl,h⟩
  · exact ⟨by omega,by simpa only [Int.natAbs_neg,Int.natAbs_natCast,h,off] using v.1⟩
  · exact ⟨by omega,by simpa only [Int.natAbs_neg,Int.natAbs_natCast,h,off] using v.2⟩

theorem Hit.unique (h : Hit d b j) (g : Hit e b j) : d=e := by
  obtain ⟨hd,sd,_,_,_,yd,c,i,ec,off,a⟩ := h
  obtain ⟨he,se,_,_,_,ye,c',i',ec',off',a'⟩ := g
  have y : d.y=e.y := by omega
  have cc : c=c' := by omega
  subst c'
  rw [y] at a
  have ii : i=i' := by omega
  subst i'
  have r : d.R=e.R := by omega
  have p : d.p=e.p := by omega
  have s : d.s=e.s := by omega
  have ad := hd.add
  have ln := hd.line
  rw [y,s] at ad
  rw [p,s] at ln
  have z : d.z=e.z := by have := he.line; omega
  have n : d.n=e.n := by
    have nm := hd.nm
    rw [z,y,← he.nm] at nm
    have a1 := he.add
    have ld := hd.le
    have le := he.le
    have alt : ((d.n:ℤ)-e.n)*(d.n-e.m)=0 := by
      have v : (d.n:ℤ)+d.m=e.n+e.m := by omega
      have w : (d.n:ℤ)*d.m=e.n*(e.m:ℤ) := by exact_mod_cast nm
      nlinarith
    rw [mul_eq_zero] at alt
    omega
  exact Data.ext_choice hd he p r n s y
#print axioms encode
#print axioms Hit.unique
end Counts
