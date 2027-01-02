import ValleyMain
namespace Multiple.Valley
variable {a b x c y : ℕ}

/-- Consecutive entries, oriented in either direction. -/
def walk (c y a b : ℕ) : ℕ → ℕ × ℕ
  | 0 => (a,b)
  | i+1 =>
    let (u,w) := walk c y a b i
    (w,7*y*w-(u+2*(w+c)))

theorem walk_pair (cp : c%8=5) (ap : 0<a) (bp : 0<b)
    (g : Pair c 7 y a b) (i : ℕ) :
    let (u,w) := walk c y a b i
    0<u ∧ 0<w ∧ Pair c 7 y u w := by
  induction i with
  | zero => exact ⟨ap,bp,g⟩
  | succ i ih =>
    obtain ⟨u,w,h⟩ : ∃ u w, walk c y a b i=(u,w) := ⟨_,_,rfl⟩
    rw [walk,h]
    rw [h] at ih
    change 0<u ∧ 0<w ∧ Pair c 7 y u w at ih
    obtain ⟨d,dp,r,sum⟩ := flip (swap ih.2.2) cp ih.2.1
    have eq : 7*y*w-(u+2*(w+c))=d := by omega
    exact ⟨ih.2.1,eq.symm ▸ dp,by rw [eq]; exact r⟩

def phase (i u w : ℕ) : Prop :=
  (i%6=0 ∧ u%4=1 ∧ w%4=3) ∨ (i%6=1 ∧ u%4=3 ∧ w%4=0) ∨
  (i%6=2 ∧ u%4=0 ∧ w%4=3) ∨ (i%6=3 ∧ u%4=3 ∧ w%4=1) ∨
  (i%6=4 ∧ u%4=1 ∧ w%4=0) ∨ (i%6=5 ∧ u%4=0 ∧ w%4=1)

theorem walk_phase (cp : c%8=5) (yp : y%4=1) (ap : 0<a) (bp : 0<b)
    (g : Pair c 7 y a b) {start : ℕ} (first : phase start a b) (i : ℕ) :
    phase (i+start) (walk c y a b i).1 (walk c y a b i).2 := by
  induction i with
  | zero => simpa [walk] using first
  | succ i ih =>
    have prev := walk_pair cp ap bp g i
    obtain ⟨u,w,h⟩ : ∃ u w, walk c y a b i=(u,w) := ⟨_,_,rfl⟩
    rw [h] at prev ih
    change 0<u ∧ 0<w ∧ Pair c 7 y u w at prev
    obtain ⟨d,_,_,sum⟩ := flip (swap prev.2.2) cp prev.2.1
    have eq : 7*y*w-(u+2*(w+c))=d := by omega
    have congr : 7*y*w%4=(3*(w%4))%4 := by
      rw [Nat.mul_mod,Nat.mul_mod 7 y,yp]
    rw [walk,h]
    change phase (i+1+start) w (7*y*w-(u+2*(w+c)))
    rw [eq]
    change phase (i+start) u w at ih
    have residue : (d+u)%4=(w+2)%4 := by omega
    clear * - ih residue
    unfold phase at ih ⊢
    rcases ih with h|h|h|h|h|h <;> omega

theorem make (cp : c%8=5) (yp : y%4=1) (xp : 0<x)
    (am : a%4=3) (xm : x%4=0) (h : Pair c 7 y a x) :
    Joint.Sol (x+c) := by
  obtain ⟨d,dp,_,sum⟩ := flip (swap h) cp xp
  have high : 7*y*x%4=0 := by rw [Nat.mul_mod,xm,mul_zero]; rfl
  let p := x+c
  obtain ⟨n,hn⟩ := (show 4 ∣ p+a by unfold p; omega)
  obtain ⟨m,hm⟩ := (show 4 ∣ p+d by unfold p; omega)
  obtain ⟨s,hs⟩ := (show 4 ∣ 7*x by omega)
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
  have cop : y.Coprime 4 := by
    rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,Nat.gcd_rec,yp]; decide
  obtain ⟨r,hr⟩ := cop.dvd_of_dvd_mul_left (show y ∣ 4*(n*m) from ⟨_,z⟩)
  have rp : 0<r := Nat.pos_of_mul_pos_left (show 0<y*r by rw [← hr]; exact Nat.mul_pos np mp)
  have e : 4*r=p*s+1 := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0<y)
    rw [hr] at z
    nlinarith only [z]
  refine ⟨n,m,p*r,np,mp,Nat.mul_pos pp rp,?_⟩
  change 4*n*m*(p*r)=p*(n*m+n*(p*r)+m*(p*r))
  calc
    _ = p*(n*m)*(4*r) := by ring
    _ = p*(n*m)*(p*s+1) := by rw [e]
    _ = p*(n*m+p*r*(n+m)) := by rw [line,hr]; ring
    _ = _ := by ring

theorem series (bm : b%4=3) (i : ℕ) :
    let c := 6*b-5
    let y := 7*b-4
    Joint.Sol ((walk c y 1 b (6*i+1)).2+c) ∧
    Joint.Sol ((walk c y b 1 (6*i+4)).2+c) := by
  let c := 6*b-5
  let y := 7*b-4
  have cp : c%8=5 := by unfold c; omega
  have yp : y%4=1 := by unfold y; omega
  have init : Pair c 7 y 1 b := by
    constructor
    · have e : 1+b+c=y := by unfold c y; omega
      have f : y+4=7*b := by unfold y; omega
      rw [e]; nlinarith only [congrArg (y*·) f]
    · intro e
      rw [Nat.mul_mod,yp] at e
      contradiction
  have aux (u w j start : ℕ) (up : 0<u) (wp : 0<w) (pair : Pair c 7 y u w)
      (ph : phase start u w) (jm : (j+start)%6=1) :
      Joint.Sol ((walk c y u w j).2+c) := by
    have r := walk_pair cp up wp pair j
    have h := walk_phase cp yp up wp pair ph j
    obtain ⟨a,x,e⟩ : ∃ a x, walk c y u w j=(a,x) := ⟨_,_,rfl⟩
    rw [e] at h r ⊢
    change 0<a ∧ 0<x ∧ Pair c 7 y a x at r
    change phase (j+start) a x at h
    unfold phase at h
    exact make cp yp r.2.1 (by omega) (by omega) r.2.2
  exact ⟨aux 1 b (6*i+1) 0 (by decide) (by omega) init (by unfold phase; omega) (by omega),
    aux b 1 (6*i+4) 3 (by omega) (by decide) (swap init) (by unfold phase; omega) (by omega)⟩

#check series
#print axioms walk_pair
#print axioms walk_phase
#print axioms make
#print axioms series
end Multiple.Valley
