import Ring.WeakFlux

noncomputable section
open MeasureTheory
namespace Dust.Spectral

def fluxD (M : Op) (x : Pair) : Field :=
  (Lmap (realize 0 (M x))).1

theorem weak_spec (M D : Op) (x : Pair) :
    realize (-1) (weakOp M D x) =
      (fluxD M x,fluxD M (rotate x)) - realize 0 (D x) := by
  simp only [weakOp,sub_apply,map_sub,ContinuousLinearMap.comp_apply,low,inclusion_spec]
  have h (v : Pair) : realize (-1) ((lAction 0).op (M v)) = Lmap (realize 0 (M v)) := by
    simpa only [zero_sub] using (lAction 0).spec (M v)
  have hx := congrArg Prod.fst (h x)
  have hy := congrArg Prod.fst (h (rotate x))
  exact congrArg (· - realize 0 (D x)) (Prod.ext hx hy)

def Multiplies (a : Plane → ℝ) (A : ScalarOp) :=
  ∀ f : Coeff, A f =ᵐ[volume] fun p => a p • f p

lemma scalar_exists {a : Plane → ℝ} {k : ℝ} (ha : Measurable a)
    (hk : 0 ≤ k) (hb : ∀ p, ‖a p‖ ≤ k) :
    ∃ A : ScalarOp, Multiplies a A ∧ ‖A‖ ≤ k :=
  ⟨weakCoeff ha (ae_of_all _ hb), weakCoeff_ae ha _, weakCoeff_bound ha hk _⟩

def Acts (M : Op) (a b c d : Plane → ℝ) :=
  ∀ x : Pair, (M x).1 =ᵐ[volume] (fun p => a p • x.1 p + b p • x.2 p) ∧
    (M x).2 =ᵐ[volume] (fun p => c p • x.1 p + d p • x.2 p)

lemma matrix_acts {a b c d : Plane → ℝ} {A B C D : ScalarOp}
    (ha : Multiplies a A) (hb : Multiplies b B) (hc : Multiplies c C) (hd : Multiplies d D) :
    Acts (matrixOp A B C D) a b c d := by
  intro x
  constructor
  · exact (Lp.coeFn_add (A x.1) (B x.2)).trans ((ha _).add (hb _))
  · exact (Lp.coeFn_add (C x.1) (D x.2)).trans ((hc _).add (hd _))

end Dust.Spectral
