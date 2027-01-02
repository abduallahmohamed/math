import ValleyMain
import Mathlib.Data.Nat.Squarefree

namespace Multiple.Valley

/-- A swap or a Vieta flip of the second coordinate. -/
def Step (c H : ℕ) (x z : ℕ × ℕ) : Prop :=
  z = x.swap ∨ (x.1 = z.1 ∧ x.2 + z.2 + 2*(x.1+c) = H*x.1)

variable {a b c t v k p y s u R : ℕ}

/-- Minimize inside the orbit of the original row, retaining its descent certificate. -/
theorem bottomPath (h : Pair c k y a b) (cp : c%8=5) (ap : 0<a) (bp : 0<b) :
    ∃ x z, 0<x ∧ x≤z ∧ Pair c k y x z ∧ 2*(x+z+c)≤k*y*x ∧
      Relation.ReflTransGen (Step c (k*y)) (x,z) (a,b) := by
  classical
  have ex : ∃ i, 0 < i ∧ ∃ j, 0 < j ∧ Pair c k y i j ∧
      Relation.ReflTransGen (Step c (k*y)) (i,j) (a,b) :=
    ⟨a,ap,b,bp,h,.refl⟩
  let i := Nat.find ex
  obtain ⟨ip,j,jp,g,path⟩ := Nat.find_spec ex
  change 0 < i at ip
  change Pair c k y i j at g
  change Relation.ReflTransGen (Step c (k*y)) (i,j) (a,b) at path
  have ij : i≤j := Nat.find_min' ex ⟨jp,i,ip,swap g,path.head (.inl rfl)⟩
  obtain ⟨l,lp,r,sum⟩ := flip g cp ip
  have path' : Relation.ReflTransGen (Step c (k*y)) (i,l) (a,b) :=
    path.head (show Step c (k*y) (i,l) (i,j) from .inr ⟨rfl,by dsimp; omega⟩)
  have il : i≤l := Nat.find_min' ex ⟨lp,i,ip,swap r,path'.head (.inl rfl)⟩
  rcases le_total j l with h'|h'
  · exact ⟨i,j,ip,ij,g,by omega,path⟩
  exact ⟨i,l,ip,il,r,by omega,path'⟩

theorem keepOne {x z : ℕ × ℕ} {H : ℕ}
    (path : Relation.ReflTransGen (Step c H) x z) (cm : c%3=1) (hm : H%3=0)
    (xm : x.1%3=1 ∧ x.2%3=1) : z.1%3=1 ∧ z.2%3=1 := by
  induction path with
  | refl => exact xm
  | @tail w z _ edge ih =>
    rcases edge with rfl|⟨one,two⟩
    · exact ⟨ih.2,ih.1⟩
    have h : H*w.1%3=0 := by rw [Nat.mul_mod,hm,zero_mul,Nat.zero_mod]
    omega

theorem kernelSplit (ts : Squarefree t) (tp : 0<t) (up : 0<u)
    (ey : y=t*u^2) (g : Pair c k y a b) (cp : c%8=5) :
    ∃ w, 0<w ∧ a+b+c=t*u*w ∧ k*a*b=t*w^2+4 := by
  have e := g.1
  rw [ey] at e
  have div : t*u^2 ∣ (a+b+c)^2 := (Nat.dvd_add_left (dvd_mul_left _ 4)).mp
    (by rw [e]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ k) a) b)
  obtain ⟨h,hh⟩ := (Nat.pow_dvd_pow_iff (by decide : 2≠0)).mp
    ((dvd_mul_left (u^2) t).trans div)
  rw [hh] at e
  have eq : h^2+4*t=k*t*a*b := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<u^2 by positivity)
    nlinarith only [e]
  have d : t ∣ h^2 := (Nat.dvd_add_left (dvd_mul_left _ 4)).mp
    (by rw [eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ k) a) b)
  obtain ⟨w,hw⟩ := (ts.dvd_pow_iff_dvd (by decide : 2≠0)).mp d
  rw [hw] at eq hh
  refine ⟨w,?_,by rw [hh]; ring,?_⟩
  · by_contra! bad
    rw [show w=0 by omega,mul_zero,mul_zero] at hh
    omega
  · apply Nat.eq_of_mul_eq_mul_left tp
    nlinarith only [eq]

private theorem kernelOnce (ap : 0<a) (ab : a≤b) (cp : c%8=5)
    (vt : v≤t) (even : t%2=0 → 2*v≤t)
    (vo : v%2=1) (ne' : v≠9) (ns : v≠25) (avoid : c%3=1 → t%3=0 → a%3=1 → b%3≠1)
    (orbit : c%3=1 → t%3≠1)
    (prod : k*a*b=t+4) (sum : a+b+c=t) (guard : k*t%4=1 → Guard a b)
    (bd : t≤2*c+8) : 14*v≤15*c+31 ∨
      (k=7 ∧ t%84=17 ∧ 7*c+11=6*t ∧ a=1 ∧ b%12=3 ∧ 7*b=t+4) := by
  by_cases e : t%2=0
  · left
    have := even e
    by_contra! bad
    have small : c=5 ∨ c=13 ∨ c=21 := by omega
    rcases small with h|h|h
    · omega
    · have := orbit (by omega)
      omega
    · omega
  have kk := seven cp (by omega : t%2=1) prod sum guard
  have low : 7*(a*b)≤t+4 := by
    rw [← prod,mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  by_cases a1 : a=1
  · rw [a1,mul_one] at prod
    by_cases is7 : k=7
    · rw [is7] at prod
      have tr := orbit (by omega)
      by_cases zero : t%3=0
      · have := avoid (by omega) zero (by omega)
        omega
      right
      exact ⟨is7,by omega,by omega,a1,by omega,prod⟩
    have big := Nat.mul_le_mul_right b (show 15≤k by omega)
    left; omega
  have a3 : 3≤a := by
    by_contra! bad
    rw [show a=2 by omega] at prod
    have tmp : t+4=2*(k*b) := by rw [← prod]; ring
    omega
  have big : 9≤a*b := Nat.mul_le_mul a3 (a3.trans ab)
  have lin : 3*(a+b)≤a*b+9 := by
    obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le a3
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (a3.trans ab)
    rw [hi,hj]; nlinarith
  left; omega


private theorem kernelBound (ap : 0<a) (ab : a≤b) (cp : c%8=5) (kp : k%2=1)
    (g : Pair c k y a b) (d : 2*(a+b+c)≤k*y*a)
    (orbit : c%3=1 → y%3≠1) (avoid : c%3=1 → y%3=0 → a%3=1 → b%3≠1)
    (vo : v%2=1) (vs : Squarefree v) (vl : 5≤v)
    (vt' : t=v ∨ t=2*v) (up : 0<u) (ey : y=t*u^2) :
    14*v≤15*c+31 ∨
      (k=7 ∧ y=v ∧ y%84=17 ∧ 7*c+11=6*y ∧ a=1 ∧ b%12=3 ∧ 7*b=y+4) := by
  have ts : Squarefree t := by
    rcases vt' with rfl|rfl
    · exact vs
    exact (Nat.squarefree_mul (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr vo))).mpr
      ⟨Nat.prime_two.prime.squarefree,vs⟩
  have tp : 0<t := by omega
  have vt : v≤t := by omega
  have even : t%2=0 → 2*v≤t := by omega
  have ne' : v≠9 := by
    intro e
    exact (Nat.squarefree_iff_prime_squarefree.mp vs 3 (by decide)) (by rw [e])
  have ns : v≠25 := by
    intro e
    exact (Nat.squarefree_iff_prime_squarefree.mp vs 5 (by decide)) (by rw [e])
  obtain ⟨w,wp,sum,prod⟩ := kernelSplit ts tp up ey g cp
  have lo : 2*w≤k*a*u := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos tp up)
    rw [ey,sum] at d
    nlinarith only [d]
  have h := mass (by omega : 0<k) up wp ab prod sum lo (rfl : u*w=u*w)
  have mp := Nat.mul_pos up wp
  rcases (show u*w=1 ∨ u*w=2 ∨ 3≤u*w by omega) with hm|hm|hm
  · have hu := Nat.le_mul_of_pos_right u wp
    have hw := Nat.le_mul_of_pos_left w up
    obtain ⟨rfl,rfl⟩ := (show u=1 ∧ w=1 by omega)
    have gg := g.2
    rw [ey] at gg
    norm_num at h prod sum gg
    norm_num at ey
    subst y

    rcases kernelOnce ap ab cp vt even vo ne' ns avoid orbit prod sum gg h with good|⟨ek,tr,eq,ea,br,eb⟩
    · exact Or.inl good
    exact Or.inr ⟨ek,by omega,tr,eq,ea,br,eb⟩
  · rw [hm] at h
    exact Or.inl (twice kp ap ab cp vt even (by omega) ne' prod sum lo hm.symm up wp h)
  exact Or.inl (largeMass vt cp hm h)

/-- Lower gap for the odd squarefree part K, including the sharp orbit certificate. -/
theorem kernelGap {f F K : ℕ} (pp : p%24=1) (fm : f%4=3) (sm : s%4=3)
    (row : Multiple.Row p f F s y) (div : R ∣ s) (offset : 4*R+c=p)
    (ko : K%2=1) (ks : Squarefree K) (kl : 5≤K)
    (ky : ∃ u, 0<u ∧ (y=K*u^2 ∨ y=2*K*u^2)) :
    6*K≤7*c+11 ∧ (14*K≤15*c+31 ∨
      (s=7*R ∧ y=K ∧ y%84=17 ∧ 7*c+11=6*K ∧
       ∃ b, b%12=3 ∧ 7*b=y+4 ∧ Relation.ReflTransGen (Step c (7*y)) (1,b) (4*R,f))) := by
  have fp := row.fp
  obtain ⟨k,hk⟩ := div
  have oz : R%2=1 ∧ k%2=1 := by
    have os : s%2=1 := by omega
    rw [hk,Nat.mul_mod] at os
    rcases (show R%2=0 ∨ R%2=1 by omega) with hr|hr <;>
      rw [hr] at os <;> omega
  have cp : c%8=5 := by omega
  have init : Pair c k y (4*R) f := by
    refine ⟨?_,fun _ => Or.inl ⟨by omega,by omega⟩⟩
    rw [show 4*R+f+c=p+f by omega,row.base,hk]
    ring

  obtain ⟨a,b,ap,ab,g,d,path⟩ := bottomPath init cp (by omega) (by omega)
  have avoid : c%3=1 → y%3=0 → a%3=1 → b%3≠1 := by
    intro cm ym am bm
    have h := keepOne path cm (by rw [Nat.mul_mod,ym,mul_zero,Nat.zero_mod]) ⟨am,bm⟩
    dsimp at h
    omega
  obtain ⟨u,up,eu⟩ := ky
  obtain ⟨t,vt,ey⟩ : ∃ t, (t=K ∨ t=2*K) ∧ y=t*u^2 := by
    rcases eu with e|e
    · exact ⟨K,.inl rfl,e⟩
    exact ⟨2*K,.inr rfl,e⟩
  rcases kernelBound ap ab cp oz.2 g d (modThree pp offset init) avoid ko ks kl vt up ey with
      good|⟨ek,ev,tr,eq,ea,br,eb⟩
  · exact ⟨by omega,Or.inl good⟩
  rw [ek,ea] at path
  exact ⟨by omega,Or.inr ⟨by rw [hk,ek,mul_comm],ev,tr,by omega,b,br,eb,path⟩⟩

#print axioms kernelGap
end Multiple.Valley
