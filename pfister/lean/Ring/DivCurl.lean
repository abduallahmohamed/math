import Mathlib.Analysis.Distribution.Sobolev

noncomputable section
open LineDeriv Laplacian TemperedDistribution
open scoped SchwartzMap
namespace Dust.Spectral

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Field := 𝓢'(Plane, ℂ)
def axes := EuclideanSpace.basisFun (Fin 2) ℝ

theorem mixed (a b : Plane) (f : Field) : ∂_{a} (∂_{b} f) = ∂_{b} (∂_{a} f) := by
  simp_rw [lineDeriv_eq_fourierMultiplierCLM, map_smul]
  rw [fourierMultiplierCLM_fourierMultiplierCLM_apply (by fun_prop) (by fun_prop),
      fourierMultiplierCLM_fourierMultiplierCLM_apply (by fun_prop) (by fun_prop), mul_comm (G := Plane → ℂ)]

def dx (f : Field) := ∂_{axes 0} f
def dy (f : Field) := ∂_{axes 1} f

def divergence (f g : Field) := dx f + dy g
def curl (f g : Field) := dx g - dy f

theorem div_curl (f g : Field) :
    dx (divergence f g) - dy (curl f g) = Δ f ∧
    dy (divergence f g) + dx (curl f g) = Δ g := by
  simp only [divergence, curl, dx, dy, laplacian_eq_sum axes, Fin.sum_univ_two,
    lineDerivOp_add, sub_eq_add_neg, lineDerivOp_neg, mixed (axes 0) (axes 1)]
  constructor <;> abel

end Dust.Spectral
#print axioms Dust.Spectral.div_curl
