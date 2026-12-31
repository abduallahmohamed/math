import Equality
import KernelGap

namespace Multiple.Valley

/-- An occurrence of r on an outward walk, with both neighboring terms identified. -/
def OrbitAt (c y u w i r f F : ℕ) : Prop :=
  (walk c y u w i).2 = r ∧
  (((walk c y u w i).1 = f ∧ (walk c y u w (i+1)).2 = F) ∨
   ((walk c y u w i).1 = F ∧ (walk c y u w (i+1)).2 = f))

namespace OrbitClass
variable {u w a b c x y i j f F r : ℕ}

def Start (b u w : ℕ) : Prop := (u=1 ∧ w=b) ∨ (u=b ∧ w=1)

def Adj (c y b : ℕ) (v : ℕ × ℕ) : Prop :=
  ∃ u w i, Start b u w ∧ (walk c y u w i=v ∨ walk c y u w i=v.swap)

theorem seed_pair (bm : b%12=3) (yc : 7*b=y+4) (cc : 6*b=c+5) :
    Pair c 7 y 1 b := by
  constructor
  · rw [show 1+b+c=y by omega]
    nlinarith only [congrArg (y*·) yc]
  · intro e
    rw [Nat.mul_mod,show y%4=1 by omega] at e
    contradiction

theorem walkNext (h : walk c y u w i=(a,x)) :
    walk c y u w (i+1)=(x,7*y*x-(a+2*(x+c))) := by
  rw [walk,h]

theorem next_sum (cp : c%8=5) (up : 0<u) (wp : 0<w)
    (g : Pair c 7 y u w) (h : walk c y u w i=(a,x)) :
    a+(walk c y u w (i+1)).2+2*(x+c)=7*y*x := by
  have prev := walk_pair cp up wp g i
  rw [h] at prev
  change 0<a ∧ 0<x ∧ Pair c 7 y a x at prev
  obtain ⟨d,_,_,sum⟩ := flip (swap prev.2.2) cp prev.2.1
  rw [walkNext h]
  change a+(7*y*x-(a+2*(x+c)))+2*(x+c)=7*y*x
  omega

theorem seed_data (seed : Start b u w) (bp : 0<b) (g : Pair c 7 y 1 b) :
    0<u ∧ 0<w ∧ Pair c 7 y u w := by
  rcases seed with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨by decide,bp,g⟩
  · exact ⟨bp,by decide,swap g⟩

theorem backward (cp : c%8=5) (bp : 0<b) (g : Pair c 7 y 1 b)
    (seed : Start b u w) (h : walk c y u w (i+1)=(x,a))
    (sum : a+f+2*(x+c)=7*y*x) : walk c y u w i=(f,x) := by
  obtain ⟨e,v,prev⟩ : ∃ e v, walk c y u w i=(e,v) := ⟨_,_,rfl⟩
  obtain ⟨up,wp,gd⟩ := seed_data seed bp g
  have rel := next_sum cp up wp gd prev
  rw [h] at rel
  change e+a+2*(v+c)=7*y*v at rel
  have vx : v=x := congrArg Prod.fst ((walkNext prev).symm.trans h)
  subst v
  rw [prev,show e=f by omega]

/-- Each step preserves occurrence in one of the two outward walks. At the
central edge the two orientations are exchanged. -/
theorem along (cp : c%8=5) (bp : 0<b) (g : Pair c 7 y 1 b)
    {v z : ℕ × ℕ} (h : Adj c y b v) (step : Step c (7*y) v z) :
    Adj c y b z := by
  obtain ⟨u,w,i,seed,h⟩ := h
  rcases step with rfl|step
  · exact ⟨u,w,i,seed,by simpa [or_comm] using h⟩
  obtain ⟨x,a⟩ := v
  obtain ⟨z,d⟩ := z
  change x=z ∧ a+d+2*(x+c)=7*y*x at step
  obtain ⟨rfl,sum⟩ := step
  change walk c y u w i=(x,a) ∨ walk c y u w i=(a,x) at h
  rcases h with h|h
  · cases i with
    | zero =>
      change (u,w)=(x,a) at h
      obtain ⟨ux,wa⟩ := Prod.mk.inj h
      subst x a
      refine ⟨w,u,1,?_,Or.inl ?_⟩
      · unfold Start at seed ⊢
        tauto
      · exact (walkNext (show walk c y w u 0=(w,u) from rfl)).trans
          (by rw [show 7*y*u-(w+2*(u+c))=d by omega])
    | succ i =>
      exact ⟨u,w,i,seed,Or.inr (backward cp bp g seed h sum)⟩
  · exact ⟨u,w,i+1,seed,Or.inl ((walkNext h).trans
      (by rw [show 7*y*x-(a+2*(x+c))=d by omega]))⟩

theorem align (cp : c%8=5) (bm : b%12=3) (g : Pair c 7 y 1 b)
    (rm : r%4=0) (sum : f+F+2*(r+c)=7*y*r) (h : Adj c y b (r,f)) :
    ∃ u w i, Start b u w ∧ OrbitAt c y u w i r f F := by
  obtain ⟨u,w,i,seed,h⟩ := h
  change walk c y u w i=(r,f) ∨ walk c y u w i=(f,r) at h
  rcases h with h|h
  · cases i with
    | zero =>
      have ur : u=r := congrArg Prod.fst (show (u,w)=(r,f) from h)
      unfold Start at seed
      omega
    | succ i =>
      refine ⟨u,w,i,seed,?_⟩
      unfold OrbitAt
      rw [backward cp (by omega) g seed h sum,h]
      exact ⟨rfl,Or.inr ⟨rfl,rfl⟩⟩
  · refine ⟨u,w,i,seed,?_⟩
    unfold OrbitAt
    rw [walkNext h,h,show 7*y*r-(f+2*(r+c))=F by omega]
    exact ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩

theorem toAdj (cp : c%8=5) (bp : 0<b) (g : Pair c 7 y 1 b) {z : ℕ × ℕ}
    (path : Relation.ReflTransGen (Step c (7*y)) (1,b) z) : Adj c y b z := by
  induction path with
  | refl => exact ⟨1,b,0,Or.inl ⟨rfl,rfl⟩,Or.inl rfl⟩
  | tail _ step ih => exact along cp bp g ih step

theorem position {t l : ℕ} (cp : c%8=5) (cm : c%3=1) (ym : y%3=2)
    (yp : y%4=1) (init : 1+b+c=y) (up : 0<u) (wp : 0<w) (g : Pair c 7 y u w)
    (ph : phase j u w) (th : phaseThree t u w) (al : alt b y l u w)
    (fm : f%4=3) (Fm : F%4=3) (rm : r%4=0) (r3 : r%3=0)
    (hit : OrbitAt c y u w i r f F) :
    (i+j)%6=1 ∧ ((t+i)%4=0 ∨ (t+i)%4=1) := by
  have v := phases cp cm ym init up wp g th al i
  have h := walk_phase cp yp up wp g ph i
  have z := v.1
  have a : (walk c y u w i).1%4=3 := by
    rcases hit.2 with h|h <;> rw [h.1] <;> assumption
  rw [hit.1] at h z
  constructor
  · clear * - h a rm
    unfold phase at h
    omega
  · clear * - z r3
    unfold phaseThree at z
    omega

end OrbitClass
open OrbitClass

/-- Necessity of the two progressions. The two neighbors determine the original
row up to their order. -/
theorem orbit_class {b c y R f F : ℕ} (bm : b%12=3) (yc : 7*b=y+4)
    (cc : 6*b=c+5) (fm : f%4=3) (r3 : (4*R)%3=0)
    (sum : f+F+2*(4*R+c)=7*y*(4*R))
    (path : Relation.ReflTransGen (Step c (7*y)) (1,b) (4*R,f)) :
    ∃ i, OrbitAt c y 1 b (12*i+1) (4*R) f F ∨ OrbitAt c y b 1 (12*i+10) (4*R) f F := by
  have cp : c%8=5 := by omega
  have bp : 0<b := by omega
  have g := seed_pair bm yc cc
  have rm : (4*R)%4=0 := by omega
  have Fm : F%4=3 := by
    have high : 7*y*(4*R)%4=0 := by rw [Nat.mul_mod,rm,mul_zero]; rfl
    omega
  obtain ⟨u,w,i,seed,hit⟩ := align cp bm g rm sum (toAdj cp bp g path)
  refine ⟨i/12,?_⟩
  rcases seed with ⟨hu,hw⟩|⟨hu,hw⟩ <;> subst u w
  · have e := position (j:=0) (t:=0) (l:=0) (b:=b) cp (by omega) (by omega)
      (by omega) (by omega) (by decide) bp g (by unfold phase; omega)
      (by unfold phaseThree; omega) (Or.inl ⟨rfl,Nat.ModEq.refl _,Nat.ModEq.refl _⟩)
      fm Fm rm r3 hit
    left
    rw [show 12*(i/12)+1=i by omega]
    exact hit
  · have e := position (j:=3) (t:=2) (l:=1) (b:=b) cp (by omega) (by omega)
      (by omega) (by omega) bp (by decide) (swap g) (by unfold phase; omega)
      (by unfold phaseThree; omega) (Or.inr ⟨rfl,Nat.ModEq.refl _,Nat.ModEq.refl _⟩)
      fm Fm rm r3 hit
    right
    rw [show 12*(i/12)+10=i by omega]
    exact hit

#print axioms orbit_class

/-- Equality in the lower kernel bound forces exactly the seed and one of
the two index progressions used in equality_family. Forward position 12i+1
has second entry x_(12i+2), and reverse position 12i+10 has second entry
x_(-12i-10). In each case both neighbors are recovered up to order. -/
theorem equality_necessary {p f F s y R c K : ℕ}
    (pp : p%24=1) (fm : f%4=3) (sm : s%4=3)
    (row : Multiple.Row p f F s y) (div : R ∣ s) (offset : 4*R+c=p)
    (ko : K%2=1) (ks : Squarefree K) (kl : 5≤K)
    (ky : ∃ u, 0<u ∧ (y=K*u^2 ∨ y=2*K*u^2)) (eq : 6*K=7*c+11) :
    s=7*R ∧ y=K ∧ Squarefree y ∧ y%84=17 ∧
    let b := (y+4)/7
    c=6*b-5 ∧ ∃ i, OrbitAt c y 1 b (12*i+1) (4*R) f F ∨
      OrbitAt c y b 1 (12*i+10) (4*R) f F := by
  rcases (kernelGap pp fm sm row div offset ko ks kl ky).2 with
    gap | ⟨hs,hk,ym,_,b,bm,byc,path⟩
  · omega
  have cc : 6*b=c+5 := by omega
  have sum : f+F+2*(4*R+c)=7*y*(4*R) := by
    rw [offset,row.sum,hs]
    ring
  refine ⟨hs,hk,hk.symm ▸ ks,ym,?_⟩
  dsimp only
  rw [show (y+4)/7=b by omega]
  exact ⟨by omega,orbit_class bm byc cc fm (by omega) sum path⟩

#print axioms equality_necessary
end Multiple.Valley
