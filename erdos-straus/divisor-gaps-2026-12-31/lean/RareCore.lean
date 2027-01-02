import Growth
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Tactic.NormNum

open scoped Classical NumberTheorySymbols
open Multiple.Valley Polynomial
namespace Rare

def SquareCount : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 1000000 ≤ p → ∀ (f : (ZMod p)[X]), 0 < f.natDegree →
    f.natDegree ≤ 14 → Squarefree f →
    ((Finset.univ.filter (fun a : ZMod p => IsSquare (f.eval a))).card : ℝ) ≤
      (p:ℝ)/2+200*(p:ℝ)^((3:ℝ)/4)

def SieveBound : Prop :=
  ∀ T : ℕ, ∃ C:ℝ, 0<C ∧ ∀ B:ℝ, 1≤B → ∀ S:Finset ℕ,
    (∀ b∈S,0<b ∧ (b:ℝ)≤B) →
    (∀ p:ℕ, Nat.Prime p → T≤p → ∃ R:Finset ℕ,
      (R.card:ℝ) ≤ (p:ℝ)/2+200*(p:ℝ)^((3:ℝ)/4) ∧ ∀ b∈S, p<b → b%p∈R) →
    (S.card:ℝ) ≤ C*Real.sqrt B

abbrev Form := ℕ → ℕ → ℕ → ℕ
abbrev ahead : Form := fun b c y => (walk c y 1 b 13).2+c
abbrev back : Form := fun b c y => (walk c y b 1 10).2+c

def Model (T : ℕ) (g : Form) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], T≤p →
    ∃ f : (ZMod p)[X], 0<f.natDegree ∧ f.natDegree≤14 ∧ Squarefree f ∧
    ∀ b c y : ℕ, b%4=3 → 7*b=y+4 → 6*b=c+5 → f.eval (b : ZMod p) = ((g b c y : ℕ) : ZMod p)

def Eligible (X : ℕ) (g : Form) (b : ℕ) : Prop :=
  3≤b ∧ b%4=3 ∧ ∃ y c p v:ℕ, 7*b=y+4 ∧ 6*b=c+5 ∧ p.Prime ∧ p%24=1 ∧
     Offset.Least p v ∧ b<v ∧ p≤X ∧ p=g b c y

theorem square {p q v : ℕ} [h : Fact q.Prime]
    (hp : p.Prime) (pp : p%24=1) (lv : Offset.Least p v)
    (qv : q<v) (q2 : 2<q) : IsSquare (p : ZMod q) := by
  have sym := Offset.below hp lv h.out.pos qv
  rw [← jacobiSym.quadratic_reciprocity_one_mod_four (by omega : p%4=1)
        (h.out.odd_of_ne_two (by omega))] at sym
  simpa using ZMod.isSquare_of_jacobiSym_eq_one sym

theorem residues {T X : ℕ} {g : Form} (steps : SquareCount) (model : Model T g)
    (S : Finset ℕ) (hs : ∀ b∈S, Eligible X g b) (q : ℕ) (hq : Nat.Prime q)
    (big : max T 1000000≤q) :
    ∃ R:Finset ℕ, (R.card:ℝ) ≤ (q:ℝ)/2+200*(q:ℝ)^((3:ℝ)/4) ∧
      ∀ b∈S, q<b → b%q∈R := by
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨f,fl,fd,fs,eval⟩ := model q (by omega)
  let R := Finset.univ.filter (fun a : ZMod q => IsSquare (f.eval a))
  refine ⟨R.image ZMod.val,?_,?_⟩
  · have card : ((R.image ZMod.val).card:ℝ) ≤ (R.card:ℝ) := by
      exact_mod_cast (Finset.card_image_le (s:=R) (f:=ZMod.val))
    exact card.trans (steps q (by omega) f fl fd fs)
  · intro b hb small
    obtain ⟨_,bm,y,c,p,v,ey,ec,hp,pp,lv,bv,_,eg⟩ := hs b hb
    refine Finset.mem_image.mpr ⟨(b : ZMod q),Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,
      ZMod.val_natCast q b⟩
    rw [eval b c y bm ey ec, ← eg]
    exact square hp pp lv (by omega) (by omega)


theorem ceiling {X b : ℕ} {g : Form} (hg : g=ahead ∨ g=back)
    (e : Eligible X g b) : (b:ℝ) ≤ (X:ℝ)^((10:ℝ)⁻¹) := by
  obtain ⟨bp,_,y,c,p,v,ey,ec,_,_,_,_,px,eg⟩ := e
  have h : b^10 ≤ X := by
    rw [eg] at px
    rcases hg with rfl|rfl
    · have a : b^14 ≤ ahead b c y := (equalityGrowth bp ey ec 1).1
      exact (Nat.pow_le_pow_right (by omega : 0<b) (by decide : 10≤14)).trans (a.trans px)
    · have a : b^10 ≤ back b c y := (equalityGrowth bp ey ec 0).2
      exact a.trans px
  rw [Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by norm_num),
      show (10:ℝ)=((10:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  exact_mod_cast h

def Conclusion : Prop :=
  ∃ C:ℝ, 0<C ∧ ∀ X:ℕ, 1≤X → ∀ S:Finset ℕ,
    (∀ b∈S, 3≤b ∧ b%4=3 ∧ ∃ y c p v:ℕ, 7*b=y+4 ∧ 6*b=c+5 ∧ p.Prime ∧ p%24=1 ∧
      Offset.Least p v ∧ b<v ∧ p≤X ∧ (p=(walk c y 1 b 13).2+c ∨ p=(walk c y b 1 10).2+c)) →
    (S.card:ℝ) ≤ C*(X:ℝ)^((1:ℝ)/20)

theorem combine {T : ℕ} (steps : SquareCount) (sieve : SieveBound)
    (front : Model T ahead) (rear : Model T back) : Conclusion := by
  obtain ⟨C,cp,hC⟩ := sieve (max T 1000000)
  refine ⟨C+C,add_pos cp cp,?_⟩
  intro X hx S hs
  let B := (X:ℝ)^((10:ℝ)⁻¹)
  have hb : 1≤B := Real.one_le_rpow (by exact_mod_cast hx) (by norm_num)
  have root : Real.sqrt B=(X:ℝ)^((1:ℝ)/20) := by
    unfold B
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul (by positivity)]
    norm_num
  let A : Form → Finset ℕ := fun g => S.filter (Eligible X g)
  have part (g : Form) (hg : g=ahead ∨ g=back) (model : Model T g) :
      ((A g).card:ℝ) ≤ C*Real.sqrt B := by
    have el : ∀ b∈A g, Eligible X g b := fun _ h => (Finset.mem_filter.mp h).2
    refine hC B hb (A g) ?_ (residues steps model (A g) el)
    intro b h
    exact ⟨lt_of_lt_of_le (by decide) (el b h).1,ceiling hg (el b h)⟩
  have sub : S ⊆ A ahead ∪ A back := by
    intro b h
    obtain ⟨bp,bm,y,c,p,v,ey,ec,hp,pp,lv,bv,px,alt⟩ := hs b h
    apply Finset.mem_union.mpr
    rcases alt with e|e
    · exact Or.inl (Finset.mem_filter.mpr ⟨h,bp,bm,y,c,p,v,ey,ec,hp,pp,lv,bv,px,e⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨h,bp,bm,y,c,p,v,ey,ec,hp,pp,lv,bv,px,e⟩)
  have card := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [←root,add_mul]
  refine le_trans ?_ (add_le_add (part ahead (Or.inl rfl) front) (part back (Or.inr rfl) rear))
  exact_mod_cast card

#print axioms combine
end Rare

namespace Rare

def ForwardConclusion : Prop :=
  ∃ C:ℝ, 0<C ∧ ∀ X:ℕ, 1≤X → ∀ S:Finset ℕ,
    (∀ b∈S, Eligible X ahead b) → (S.card:ℝ) ≤ C*(X:ℝ)^((1:ℝ)/28)

/-- Keep the sharper exponent when counting j=14 on its own. -/
theorem forwardBound {T : ℕ} (steps : SquareCount) (sieve : SieveBound)
    (front : Model T ahead) : ForwardConclusion := by
  obtain ⟨C,cp,hC⟩ := sieve (max T 1000000)
  refine ⟨C,cp,?_⟩
  intro X hx S hs
  let B := (X:ℝ)^((14:ℝ)⁻¹)
  have hb : 1≤B := Real.one_le_rpow (by exact_mod_cast hx) (by norm_num)
  have root : Real.sqrt B=(X:ℝ)^((1:ℝ)/28) := by
    unfold B
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul (by positivity)]
    norm_num
  rw [←root]
  refine hC B hb S ?_ (residues steps front S hs)
  intro b h
  obtain ⟨bp,_,y,c,p,v,ey,ec,_,_,_,_,px,eg⟩ := hs b h
  have ceil : b^14 ≤ X := (show b^14 ≤ ahead b c y from
    (equalityGrowth bp ey ec 1).1).trans (by omega)
  refine ⟨by omega,?_⟩
  unfold B
  rw [Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by norm_num),
      show (14:ℝ)=((14:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  exact_mod_cast ceil

#print axioms forwardBound
end Rare
