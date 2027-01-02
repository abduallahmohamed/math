import Ring.WeightedSlice
import Ring.ForceAngle
import Ring.EvenAngle
import Ring.ForceLabel
noncomputable section
open Dust.Finite Dust.Clock Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 1000000
variable {ε t : ℝ} {W : XY → XY}

def angularMean (g : Space → ℝ) (x : Space) :=
  ∫ t in Ioc (-1:ℝ) 1, g (spin (π*t) x)

theorem averaged_source (he : ε ∈ Ioc (0:ℝ) (1/24)) (hw : BaselineChart W)
    {g : Space → ℝ} (hm : Measurable g) (hi : Integrable (fun y => limitDensity ε W y * g y)) :
    2 * (∫ y, limitDensity ε W y * g y) =
      π * (∫ a, density a * angularMean g (atMeridian ε W a)) := by
  rw [spin_average hi ((limit_smooth he hw).continuous.measurable.mul hm),
    ← weighted_slice he hw (angularMean g) (angle_invariant (f:=g))]
  simp only [limit_axial,integral_const_mul,angularMean]

def polarFlux (ε : ℝ) (W : XY → XY) (p : XY) (k : Fin 3) (y : Space) :=
  π * ε * fluxKernel k (atMeridian ε W p - y)

lemma polarFlux_mean (ε : ℝ) (W : XY → XY) (p q : XY) (k : Fin 3) (hk : k = 0 ∨ k = 2) :
    angularMean (polarFlux ε W p k) (atMeridian ε W q) =
      2 * Dust.Finite.force ε (radiusAt ε W q) (if k=0 then 1 else 0)
        (if k=2 then 1 else 0) ((deform W p).1 - (deform W q).1)
        ((deform W p).2 - (deform W q).2) := by
  unfold angularMean polarFlux Dust.Finite.force
  simp_rw [force_angle ε W p q k hk]
  exact even_angle (component_even _ _ _ _ _ _)

theorem averaged_flux (he : ε ∈ Ioc (0:ℝ) (1/24)) (hw : BaselineChart W)
    (p : XY) (k : Fin 3) (hk : k = 0 ∨ k = 2) :
    ε * (∫ y, fluxKernel k (atMeridian ε W p - y) * limitDensity ε W y) =
      signedField W (closedRegion (3/2)) density
        (radialPart ε (if k=0 then 1 else 0) (if k=2 then 1 else 0)) (deform W p) := by
  have hm : Measurable (polarFlux ε W p k) :=
    measurable_const.mul ((flux_measurable k).comp (measurable_const.sub measurable_id))
  obtain ⟨C,hc,hb⟩ := compact_decay (limit_smooth he hw).continuous (limit_compact he hw)
  have hi := newton_finite (n:=2) le_rfl hc (flux_measurable k)
    (limit_smooth he hw).continuous.measurable (newton_flux_bound k) hb (atMeridian ε W p)
  have heq (y : Space) : limitDensity ε W y * polarFlux ε W p k y =
      π * ε * (fluxKernel k (atMeridian ε W p - y) * limitDensity ε W y) := by
    unfold polarFlux
    ring
  have hf : Integrable (fun y => limitDensity ε W y * polarFlux ε W p k y) := by
    simp_rw [heq]
    exact hi.const_mul _
  have ht := averaged_source he hw hm hf
  simp_rw [heq,polarFlux_mean ε W p _ k hk,mul_left_comm (density _) 2] at ht
  rw [integral_const_mul,integral_const_mul] at ht
  rw [force_label]
  apply mul_left_cancel₀ (show 2 * π ≠ 0 by positivity)
  linear_combination ht
end Dust.Spectral
