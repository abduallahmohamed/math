import ValleySeries
import Mathlib.Algebra.Squarefree.Basic

namespace Multiple.Valley
variable {a b c y i x n m p s z : ℕ}

/-- Equality records the gcd itself, which is odd squarefree. -/
def Marked (p R y c : ℕ) : Prop :=
  1 < p ∧ p%24=1 ∧ 0<R ∧ 4*R+c=p ∧ 6*y=7*c+11 ∧ Squarefree y ∧ y%84=17 ∧
  ∃ n m z : ℕ, 0<n ∧ n≤m ∧ 0<z ∧ p.Coprime (n*m) ∧
    4*n*m*(p*z)=p*(n*m+n*(p*z)+m*(p*z)) ∧
    4*z=p*(7*R)+1 ∧ n+m=y*(7*R) ∧ n*m=y*z ∧ Nat.gcd (Nat.gcd n m) (p*z)=y

theorem common_eq (yp : 0<y) (sf : Squarefree y) (line : 4*z=p*s+1)
    (add : n+m=y*s) (prod : n*m=y*z) (cop : p.Coprime (n*m)) :
    Nat.gcd (Nat.gcd n m) (p*z)=y := by
  have yadd : y ∣ n+m := ⟨s,add⟩
  have yprod : y ∣ n*m := ⟨z,prod⟩
  have yn : y ∣ n := by
    apply (sf.dvd_pow_iff_dvd (by decide : 2≠0)).mp
    have dvd := dvd_mul_of_dvd_right yadd n
    rw [mul_add] at dvd
    rw [sq]
    exact (Nat.dvd_add_left yprod).mp dvd
  have ym : y ∣ m := (Nat.dvd_add_right yn).mp yadd
  have yz : y ∣ z := by
    apply Nat.dvd_of_mul_dvd_mul_left yp
    rw [← prod]
    exact Nat.mul_dvd_mul yn ym
  refine Nat.dvd_antisymm ?_ (Nat.dvd_gcd (Nat.dvd_gcd yn ym) (dvd_mul_of_dvd_right yz p))
  let d := Nat.gcd (Nat.gcd n m) (p*z)
  have dg : d ∣ n.gcd m := Nat.gcd_dvd_left _ _
  have dn := dg.trans (Nat.gcd_dvd_left n m)
  have dm := dg.trans (Nat.gcd_dvd_right n m)
  have dp : d.Coprime p := cop.symm.of_dvd_left (dvd_mul_of_dvd_left dn m)
  have dz : d ∣ z := dp.dvd_of_dvd_mul_left (Nat.gcd_dvd_right _ _)
  have zs : z.Coprime s := by
    apply Nat.coprime_of_dvd'
    intro k _ kz ks
    have e := dvd_mul_of_dvd_right kz 4
    rw [line] at e
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_right ks p)).mp e
  apply (zs.of_dvd_left dz).dvd_of_dvd_mul_right
  rw [← add]
  exact dvd_add dn dm

def alt (b y i u w : ℕ) : Prop :=
  (i%2=0 ∧ u ≡ 1 [MOD y] ∧ w ≡ b [MOD y]) ∨
  (i%2=1 ∧ u ≡ b [MOD y] ∧ w ≡ 1 [MOD y])

def phaseThree (i u w : ℕ) : Prop :=
  (i%4=0 ∧ u%3=1 ∧ w%3=0) ∨ (i%4=1 ∧ u%3=0 ∧ w%3=0) ∨
  (i%4=2 ∧ u%3=0 ∧ w%3=1) ∨ (i%4=3 ∧ u%3=1 ∧ w%3=1)

theorem phase_aux {u w d : ℕ} (e : d+u+2*(w+c)=7*y*w)
    (cp : c%3=1) (yp : y%3=2) (ph : phaseThree i u w) : phaseThree (i+1) w d := by
  have hr : 7*y*w%3=(2*(w%3))%3 := by
    rw [Nat.mul_mod,Nat.mul_mod 7 y,yp]
  have f : (d+u)%3=1 := by omega
  clear * - ph f
  unfold phaseThree at *
  rcases ph with h|h|h|h <;> omega

theorem alt_aux {u w d : ℕ} (e : d+u+2*(w+c)=7*y*w)
    (init : 1+b+c=y) (ph : alt b y i u w) : alt b y (i+1) w d := by
  have step (a t : ℕ) (eq : a+t+c=y) (hu : u ≡ a [MOD y]) (hw : w ≡ t [MOD y]) :
      d ≡ a [MOD y] := by
    have z : d+u+2*(w+c) ≡ a+a+2*(t+c) [MOD y] := by
      rw [e,show a+a+2*(t+c)=2*y by rw [← eq]; ring]
      have dvd : y ∣ 7*y*w := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_refl y) 7) w
      exact (Nat.modEq_zero_iff_dvd.mpr dvd).trans
        (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)).symm
    exact hu.add_right_cancel (((hw.add (Nat.ModEq.refl c)).mul_left 2).add_right_cancel z)
  rcases ph with ⟨hi,h1,h2⟩|⟨hi,h1,h2⟩
  · exact Or.inr ⟨by omega,h2,step 1 b init h1 h2⟩
  · exact Or.inl ⟨by omega,h2,step b 1 (by omega) h1 h2⟩

theorem phases {u w j l : ℕ} (cp : c%8=5) (cm : c%3=1) (ym : y%3=2)
    (init : 1+b+c=y) (up : 0<u) (wp : 0<w) (g : Pair c 7 y u w)
    (three : phaseThree j u w) (al : alt b y l u w) (i : ℕ) :
    let t := walk c y u w i
    phaseThree (j+i) t.1 t.2 ∧ alt b y (l+i) t.1 t.2 := by
  induction i with
  | zero => exact ⟨three,al⟩
  | succ i ih =>
    have prev := walk_pair cp up wp g i
    obtain ⟨a,x,h⟩ : ∃ a x, walk c y u w i=(a,x) := ⟨_,_,rfl⟩
    rw [h] at prev ih
    change 0<a ∧ 0<x ∧ Pair c 7 y a x at prev
    change phaseThree (j+i) a x ∧ alt b y (l+i) a x at ih
    obtain ⟨d,_,_,sum⟩ := flip (swap prev.2.2) cp prev.2.1
    have eq : 7*y*x-(a+2*(x+c))=d := by omega
    have step : d+a+2*(x+c)=7*y*x := by omega
    rw [walk,h]
    change phaseThree (j+i+1) x (7*y*x-(a+2*(x+c))) ∧ alt b y (l+i+1) x (7*y*x-(a+2*(x+c)))
    rw [eq]
    exact ⟨phase_aux step cm ym ih.1,alt_aux step init ih.2⟩

theorem coprime_input (altx : x ≡ 1 [MOD y]) (init : 1+b+c=y) (eq : y+4=7*b)
    (ym : y%84=17) : (x+c).Coprime y := by
  have add : y ∣ x+c+b := by
    apply Nat.modEq_zero_iff_dvd.mp
    have e : 1+c+b=y := by omega
    exact ((altx.add (Nat.ModEq.refl c)).add (Nat.ModEq.refl b)).trans
      (Nat.modEq_zero_iff_dvd.mpr (e ▸ dvd_refl y))
  apply Nat.coprime_of_dvd'
  intro k _ kp ky
  have kb : k ∣ b := (Nat.dvd_add_right kp).mp (ky.trans add)
  have mid := dvd_mul_of_dvd_right kb 7
  rw [← eq] at mid
  have k4 := (Nat.dvd_add_right ky).mp mid
  have cp : y.Coprime 4 := by
    rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,Nat.gcd_rec,show y%4=1 by omega]; decide
  simpa [cp.gcd_eq_one] using (Nat.dvd_gcd ky k4)

theorem marked_intro {R : ℕ} (cp : c%8=5) (cm : c%3=1) (xm : x%3=0)
    (pos : 0<x) (off : x=4*R) (pdef : p=x+c)
    (yp : y%84=17) (sf : Squarefree y) (cy : 6*y=7*c+11)
    (cop : p.Coprime y) (np : 0<n) (mp : 0<m) (zp : 0<z)
    (sum : n+m=y*(7*R)) (prod : n*m=y*z) (line : 4*z=p*(7*R)+1) :
    Marked p R y c := by
  have h : p%4=1 := by omega
  have v : p*(7*R)%4=(7*R)%4 := by rw [Nat.mul_mod,h,one_mul,Nat.mod_mod]
  have pp : p%24=1 := by omega
  have cx : p.Coprime z := by
    apply Nat.coprime_of_dvd'
    intro k _ kp kz
    have e := dvd_mul_of_dvd_right kz 4
    rw [line] at e
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_left kp _)).mp e
  have cp' : p.Coprime (n*m) := by rw [prod]; exact cop.mul_right cx
  have common := common_eq (by omega) sf line sum prod cp'
  have eq : 4*n*m*(p*z)=p*(n*m+n*(p*z)+m*(p*z)) := by
    calc
      _ = p*(n*m)*(4*z) := by ring
      _ = p*(n*m)*(p*(7*R)+1) := by rw [line]
      _ = p*(n*m+p*z*(n+m)) := by rw [sum,prod]; ring
      _ = _ := by ring
  refine ⟨by omega,pp,by omega,by omega,cy,sf,yp,?_⟩
  rcases le_total n m with hle|hle
  · exact ⟨n,m,z,np,hle,zp,cp',eq,line,sum,prod,common⟩
  · refine ⟨m,n,z,mp,hle,zp,by rw [mul_comm]; exact cp',?_,line,by rw [add_comm]; exact sum,
      by rw [mul_comm]; exact prod,by rw [Nat.gcd_comm m n]; exact common⟩
    convert eq using 1 <;> ring

theorem marked_of_pair (cp : c%8=5) (cm : c%3=1) (ym : y%84=17) (sf : Squarefree y)
    (cy : 6*y=7*c+11) (cop : (x+c).Coprime y) (xp : 0<x)
    (am : a%4=3) (xm : x%4=0) (x3 : x%3=0) (h : Pair c 7 y a x) :
    Marked (x+c) (x/4) y c := by
  obtain ⟨d,dp,_,sum⟩ := flip (swap h) cp xp
  have high : 7*y*x%4=0 := by rw [Nat.mul_mod,xm,mul_zero]; rfl
  let p := x+c
  obtain ⟨n,hn⟩ := (show 4 ∣ p+a by unfold p; omega)
  obtain ⟨m,hm⟩ := (show 4 ∣ p+d by unfold p; omega)
  let s := 7*(x/4)
  have hs : 7*x=4*s := by unfold s; omega
  have pp : 0<p := by unfold p; omega
  have np : 0<n := by omega
  have mp : 0<m := by omega
  have line : n+m=y*s := by
    unfold p at *
    nlinarith only [sum,hn,hm,congrArg (y*·) hs]
  have z : 4*(n*m)=y*(p*s+1) := by
    have e := h.1
    rw [show a+x+c=p+a by unfold p; omega,hn] at e
    nlinarith only [e,congrArg (fun t => a*y*t) hs,congrArg (fun t => y*s*t) hn,
      congrArg (fun t => 4*n*t) line]
  have cy4 : y.Coprime 4 := by
    rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,Nat.gcd_rec,show y%4=1 by omega]; decide
  obtain ⟨r,hr⟩ := cy4.dvd_of_dvd_mul_left (show y ∣ 4*(n*m) from ⟨_,z⟩)
  have rp : 0<r := Nat.pos_of_mul_pos_left (show 0<y*r by rw [← hr]; exact Nat.mul_pos np mp)
  have e : 4*r=p*s+1 := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0<y)
    rw [hr] at z
    nlinarith only [z]
  exact marked_intro cp cm x3 xp (by omega) rfl ym sf cy cop np mp rp line hr e

/-- In order, indices 12i+2 and -12i-10 of the two-sided sequence. -/
theorem equality_family (ym : y%84=17) (sf : Squarefree y) (i : ℕ) :
    let b := (y+4)/7
    let c := 6*b-5
    let x := (walk c y 1 b (12*i+1)).2
    let w := (walk c y b 1 (12*i+10)).2
    Marked (x+c) (x/4) y c ∧ Marked (w+c) (w/4) y c := by
  let b := (y+4)/7
  let c := 6*b-5
  have bm : b%12=3 := by unfold b; omega
  have cp : c%8=5 := by unfold c; omega
  have cm : c%3=1 := by unfold c; omega
  have yp : y%4=1 := by omega
  have f : y+4=7*b := by unfold b; omega
  have g : 1+b+c=y := by unfold c; omega
  have cy : 6*y=7*c+11 := by omega
  have init : Pair c 7 y 1 b := by
    constructor
    · rw [g]; nlinarith only [congrArg (y*·) f]
    · intro e
      rw [Nat.mul_mod,yp] at e
      contradiction
  have aux (u w j start t l : ℕ) (up : 0<u) (wp : 0<w) (pair : Pair c 7 y u w)
      (ph : phase start u w) (th : phaseThree t u w) (al : alt b y l u w)
      (jm : (j+start)%6=1) (jt : (t+j)%4=1 ∨ (t+j)%4=0) (jl : (l+j)%2=1) :
      let x := (walk c y u w j).2
      Marked (x+c) (x/4) y c := by
    have r := walk_pair cp up wp pair j
    have h := walk_phase cp yp up wp pair ph j
    have v := phases cp cm (by omega) g up wp pair th al j
    obtain ⟨a,x,e⟩ : ∃ a x, walk c y u w j=(a,x) := ⟨_,_,rfl⟩
    rw [e] at h r v ⊢
    change 0<a ∧ 0<x ∧ Pair c 7 y a x at r
    change phase (j+start) a x at h
    change phaseThree (t+j) a x ∧ alt b y (l+j) a x at v
    have modx : x ≡ 1 [MOD y] := by
      rcases v.2 with k|k
      · have := k.1; omega
      · exact k.2.2
    have xx : x%3=0 := by
      have z := v.1
      unfold phaseThree at z
      omega
    unfold phase at h
    exact marked_of_pair cp cm ym sf cy (coprime_input modx g f ym) r.2.1 (by omega) (by omega) xx r.2.2
  exact ⟨aux 1 b (12*i+1) 0 0 0 (by decide) (by omega) init (by unfold phase; omega)
    (by unfold phaseThree; omega) (Or.inl ⟨rfl,Nat.ModEq.refl _,Nat.ModEq.refl _⟩) (by omega) (by omega) (by omega),
    aux b 1 (12*i+10) 3 2 1 (by omega) (by decide) (swap init) (by unfold phase; omega)
    (by unfold phaseThree; omega) (Or.inr ⟨rfl,Nat.ModEq.refl _,Nat.ModEq.refl _⟩) (by omega) (by omega) (by omega)⟩

#print axioms equality_family
end Multiple.Valley
