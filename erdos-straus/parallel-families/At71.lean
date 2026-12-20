import Class121

namespace At71

def Answer (p : ℤ) : Prop :=
  ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 4*x*y*z = p*(y*z+x*z+x*y)

private theorem ordinary (p X h k : ℤ) (hp : 0 < p) (e : p+71 = 120*X)
    (hh : 0 < h) (hk : h*k = 900) (hr : 71 ∣ 4*h*X+1) : Answer p := by
  obtain ⟨q,hq⟩ := hr
  have hX : 0 < X := by omega
  have ht : 0 < h*X := mul_pos hh hX
  have hq0 : 0 < q := by linarith only [ht,hq]
  have sol : Class121.Solved p := by
    refine Class121.cert p 71 q (30*X) (h*X) (k*X) hp (by decide) hq0 ht (by decide)
      (by omega) ?_ ?_
    · linarith only [hq]
    · nlinarith only [congrArg (fun u : ℤ => u*X^2) hk]
  obtain ⟨_,_,n,_,y,z,_,_,hn,_,hy,hz,_,_,_,_,_,he⟩ := sol
  exact ⟨n,y,z,hn,hy,hz,he⟩

private theorem ratio (p X a b d : ℤ) (hp : 0 < p) (e : p+71 = 120*X)
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hk : a*b*d = 30)
    (hr : 71 ∣ a*X+b) : Answer p := by
  obtain ⟨c,hc⟩ := hr
  have hX : 0 < X := by omega
  have hc0 : 0 < c := by nlinarith only [mul_pos ha hX, hb, hc]
  let x := a*X
  have hx : 0 < x := mul_pos ha hX
  have hn : 4*(x*b*d) = p+71 := by
    unfold x
    nlinarith only [congrArg (fun u : ℤ => u*X) hk,e]
  have he : 4*(x*b*d)*c = p*c + x+b := by
    rw [hn]
    unfold x
    nlinarith only [hc]
  refine ⟨x*b*d,p*x*c*d,p*b*c*d,by positivity,by positivity,by positivity,?_⟩
  nlinarith only [congrArg (fun u : ℤ => u*(p^2*x*b*c*d^2)) he]

private theorem special (p : ℤ) (hp : 0 < p) (hr : p%71=53) : Answer p := by
  let a := (p+18)/71
  have ha : 0 < a := by unfold a; omega
  have he : 71*a=p+18 := by unfold a; omega
  refine ⟨18*p,a*p,18*a,by positivity,by positivity,by positivity,?_⟩
  nlinarith only [congrArg (fun u : ℤ => u*(18*p^2*a)) he]

/-- Nonzero nonsquare residues modulo 71 other than 17. -/
def Covered (p : ℤ) : Prop :=
  p%71=7 ∨ p%71=11 ∨ p%71=13 ∨ p%71=14 ∨ p%71=21 ∨ p%71=22 ∨
  p%71=23 ∨ p%71=26 ∨ p%71=28 ∨ p%71=31 ∨ p%71=33 ∨ p%71=34 ∨
  p%71=35 ∨ p%71=39 ∨ p%71=41 ∨ p%71=42 ∨ p%71=44 ∨ p%71=46 ∨
  p%71=47 ∨ p%71=51 ∨ p%71=52 ∨ p%71=53 ∨ p%71=55 ∨ p%71=56 ∨
  p%71=59 ∨ p%71=61 ∨ p%71=62 ∨ p%71=63 ∨ p%71=65 ∨ p%71=66 ∨
  p%71=67 ∨ p%71=68 ∨ p%71=69 ∨ p%71=70

theorem shared (p : ℤ) (hp : 0 < p) (ha : p%120=49) (hr : Covered p) : Answer p := by
  let X := (p+71)/120
  have e : p+71 = 120*X := by unfold X; omega
  clear ha
  unfold Covered at hr
  rcases hr with r | r | r | r | r | r | r | r | r | r | r | r | r | r | r | r | r | r | r | r | r | r | r | r | r | r | r | r | r | r | r | r | r | r
  · exact ratio p X 1 10 3 hp e (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact ordinary p X 36 25 hp e (by decide) (by decide) (by omega)
  · exact ratio p X 3 5 2 hp e (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact ordinary p X 150 6 hp e (by decide) (by decide) (by omega)
  · exact ratio p X 1 30 1 hp e (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact ordinary p X 18 50 hp e (by decide) (by decide) (by omega)
  · exact ratio p X 2 15 1 hp e (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact ratio p X 3 10 1 hp e (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact ordinary p X 4 225 hp e (by decide) (by decide) (by omega)
  · exact ratio p X 3 1 10 hp e (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact ordinary p X 12 75 hp e (by decide) (by decide) (by omega)
  · exact ordinary p X 20 45 hp e (by decide) (by decide) (by omega)
  · exact ordinary p X 60 15 hp e (by decide) (by decide) (by omega)
  · exact ratio p X 1 5 6 hp e (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact ordinary p X 1 900 hp e (by decide) (by decide) (by omega)
  · exact ratio p X 6 5 1 hp e (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact ordinary p X 9 100 hp e (by decide) (by decide) (by omega)
  · exact ratio p X 1 15 2 hp e (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact ordinary p X 90 10 hp e (by decide) (by decide) (by omega)
  · exact ratio p X 6 1 5 hp e (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact ordinary p X 450 2 hp e (by decide) (by decide) (by omega)
  · exact special p hp r
  · exact ratio p X 2 5 3 hp e (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact ordinary p X 2 450 hp e (by decide) (by decide) (by omega)
  · exact ordinary p X 180 5 hp e (by decide) (by decide) (by omega)
  · exact ordinary p X 3 300 hp e (by decide) (by decide) (by omega)
  · exact ratio p X 3 2 5 hp e (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact ratio p X 15 1 2 hp e (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact ordinary p X 5 180 hp e (by decide) (by decide) (by omega)
  · exact ordinary p X 6 150 hp e (by decide) (by decide) (by omega)
  · exact ratio p X 30 1 1 hp e (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact ordinary p X 10 90 hp e (by decide) (by decide) (by omega)
  · exact ordinary p X 15 60 hp e (by decide) (by decide) (by omega)
  · exact ordinary p X 30 30 hp e (by decide) (by decide) (by omega)

theorem twoFamilies (p : ℤ) (hp : 0 < p) (ha : p%840=289 ∨ p%840=529)
    (hr : Covered p) : Answer p := by
  apply shared p hp _ hr
  omega

#print axioms twoFamilies
end At71
