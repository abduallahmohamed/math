import Ring.SpacePairTest
import Ring.SpatialMatrix
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 1400000

variable {s : ℝ} {hs : 3/2 < s-1} {u : Vec} {P : Space → Space}
  {φ : Domain → ℝ} {x : Coeff} {F : Space → ℝ}

def adjField (hs : 3/2 < s-1) (u : Vec) (i j : Fin 3) (x : Coeff) :=
  (if j = i then x else 0) - weakProduct hs (correction hs u i j) x

theorem adjField_ae (h : ChartRep hs u P) (i j : Fin 3)
    (hx : x =ᵐ[volume] fun p : Domain => (F p.ofLp : ℂ)) :
    adjField hs u i j x =ᵐ[volume] fun p : Domain =>
      ((chartAdj P p.ofLp j i * F p.ofLp : ℝ) : ℂ) := by
  unfold adjField
  filter_upwards [Lp.coeFn_sub (if j = i then x else 0)
    (weakProduct hs (correction hs u i j) x),weakProduct_ae hs (correction hs u i j) x,
    hx,Lp.coeFn_zero ℂ 2 (volume : Measure Domain)] with p hp hm he hz
  rw [hp,Pi.sub_apply,hm,chart_corr h,he,Complex.ofReal_mul]
  split <;> simp only [he,hz,Pi.zero_apply] <;> ring

theorem adj_sum (hs : 3/2 < s-1) (u : Vec) (i : Fin 3) (x : Coeff) :
    columnFlux hs u i x = ∑ j, D j (represent 0 (adjField hs u i j x)) := by
  let T (j : Fin 3) := (lineDerivOpCLM ℝ Field (axes j)).comp (represent 0)
  change T i x - ∑ j, T j (weakProduct hs (correction hs u i j) x) =
    ∑ j, T j (adjField hs u i j x)
  simp only [adjField,map_sub,apply_ite (T _),map_zero,Finset.sum_sub_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem chart_test (h : ChartRep hs u P) (hx : x =ᵐ[volume] fun p : Domain => (F p.ofLp : ℂ))
    (hk : HasCompactSupport φ) (hd : ContDiff ℝ ∞ φ) (i : Fin 3) :
    columnFlux hs u i x (realTest φ hk hd) = -(chartPair P i F (spaceTest φ) : ℂ) := by
  rw [adj_sum,chartPair,Complex.ofReal_sum,← Finset.sum_neg_distrib]
  simp only [Fin.sum_univ_three,add_apply]
  have he (j : Fin 3) := real_deriv (F := fun y => chartAdj P y j i * F y)
    (adjField_ae h i j hx) hk hd j
  rw [he,he,he]

theorem source_test (h : ChartRep hs u P)
    (hx : ∀ p : Domain, sobolevEmbed hs x p = (F p.ofLp : ℂ))
    (hk : HasCompactSupport φ) (hd : ContDiff ℝ ∞ φ) :
    represent (s-1) (pushSource hs u x) (realTest φ hk hd) =
      ((∫ y, (fderiv ℝ P y).det * F y * spaceTest φ y : ℝ) : ℂ) := by
  rw [← lower_spec (by linarith : 0 ≤ s-1)]
  apply real_eval (F := fun y => (fderiv ℝ P y).det * F y) _ hk hd
  filter_upwards [lower_zero_ae hs (pushSource hs u x)] with p hp
  rw [hp,source_eval,chart_det h,hx,Complex.ofReal_mul]

end Dust.Spectral.Spatial
