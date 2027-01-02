import Ring.GaugeCoercive
import Ring.GaugeEnergy

noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace Dust.Gauge
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {C : Space → V} {D F DF : Fin 3 → Space → V}

/-- A decaying gauge field vanishes under the pointwise perturbation bound.
The field alone carries the decay assumption. -/
theorem vanishes_minimal {S : Space → V}
    (hc : Continuous C) (hdc : ∀ i, Continuous (D i))
    (hfc : ∀ i, Continuous (F i)) (hdfc : ∀ i, Continuous (DF i))
    (dc : Decays C)
    (hd : ∀ i x, HasLineDerivAt ℝ C (D i x) x (e i))
    (hF : ∀ i x, HasLineDerivAt ℝ (F i) (DF i x) x (e i))
    (hpde : ∀ x, ∑ i, DF i x = S x)
    (hbound : ∀ x, (∑ i, ‖D i x - F i x‖^2) + (1 + ‖x‖^2) * ‖S x‖^2 ≤
      (1/10 : ℝ)^2 * (energy D x + weight C x)) : C = 0 := by
  have hc' (i : Fin 3) : Continuous (guardFlux C F i) := by
    have h := hfc i
    unfold guardFlux transport flux weight
    fun_prop (disch := (intros; positivity))
  have hg (i : Fin 3) : Continuous (guardDiv C D F DF i) := by
    have h₁ := hfc i
    have h₂ := hdc i
    have h₃ := hdfc i
    unfold guardDiv dTransport diffFlux weight
    fun_prop (disch := (intros; positivity))
  have hl (i : Fin 3) (x : Space) :
      HasLineDerivAt ℝ (guardFlux C F i) (guardDiv C D F DF i x) x (e i) := by
    have h₁ := transport_deriv i x (hd i x) (hF i x)
    have h₂ := flux_deriv x i (hd i x)
    unfold HasLineDerivAt at *
    exact h₁.fun_add (h₂.div_const 3)
  have he (x : Space) : 0 ≤ energy D x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hp (x : Space) : 0 ≤ ∑ i, guardDiv C D F DF i x := by
    have hw : 0 ≤ weight C x := by unfold weight; positivity
    linarith only [energy_positive hpde hbound x,he x,hw]
  have hz := coercive_zero hc' hg hl ((dc.squares hc).const_mul 1000)
    (fun _ => by positivity) hp (energy_transport hpde hbound)
  funext x
  change C x = 0
  by_contra hn
  have hw : 0 < weight C x := by
    have h := norm_pos_iff.mpr hn
    unfold weight
    positivity
  linarith only [energy_positive hpde hbound x,he x,hw,hz x]

end Dust.Gauge
