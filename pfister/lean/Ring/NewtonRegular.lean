import Ring.AxisDifferential
import Ring.NewtonExpansion
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ContDiff BoundedContinuousFunction
namespace Dust.Spectral
set_option maxHeartbeats 1000000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {C : ℝ} {b : Space → ℝ}

def stillChart : SpaceChange ℝ where
  u := 0
  smooth _ := contDiff_const
  cost := 0
  nonneg := le_rfl
  bound v x := by simp

theorem pack_density (mb : Continuous b) (hb : ∀ y, |b y| ≤ C * massWeight y) :
    ∃ a : spatialAmp, movingDensity stillChart 0 a = b := by
  have hp (x : Space) : 0 < massWeight x := by
    unfold massWeight
    have := radius_nn x
    positivity
  have hw : Continuous massWeight := by
    unfold massWeight
    exact ((continuous_const.add radial_cont).inv₀ (fun x => by change 1 + radial x ≠ 0; have := radius_nn x; positivity)).pow 4
  let a : spatialAmp := BoundedContinuousFunction.ofNormedAddCommGroup _
    (mb.div hw (fun x => (hp x).ne')) C (fun x => by
      rw [Real.norm_eq_abs,Pi.div_apply,abs_div,abs_of_pos (hp x)]
      exact (div_le_iff₀ (hp x)).mpr (hb x))
  refine ⟨a,?_⟩
  funext x
  have h := (movingDensity_apply stillChart).self_of_nhds a x
  simp only [movedPoint,map_zero,Pi.zero_apply,add_zero] at h
  rw [h]
  exact mul_div_cancel₀ _ (hp x).ne'

theorem flux_continuous (mb : Continuous b) (hb : ∀ y, |b y| ≤ C * massWeight y)
    (k : Fin 3) : Continuous (fun x => ∫ y, fluxKernel k (x-y) * b y) := by
  obtain ⟨a,rfl⟩ := pack_density mb hb
  have hp (x : Space) : (1 + radial x)^2 ≠ 0 := by have := radius_nn x; positivity
  apply ((movingFlux stillChart k 0 a).continuous.div
    ((continuous_const.add radial_cont).pow 2) hp).congr
  intro x
  change movingFlux stillChart k 0 a x / (1 + radial x)^2 = _
  rw [(movingFlux_eq stillChart).self_of_nhds k a x]
  simp only [movedPoint,map_zero,Pi.zero_apply,add_zero]
  exact mul_div_cancel_left₀ _ (hp x)

theorem raw_differentiable (hc : 0 ≤ C) (mb : Continuous b)
    (hb : ∀ y, |b y| ≤ C * massWeight y) : Differentiable ℝ (rawPotential b) :=
  axis_differentiable (g := fun k x => -(∫ y, fluxKernel k (x-y) * b y))
    (fun k => (flux_continuous mb hb k).neg) (rawPotential_line hc mb hb)

theorem raw_c1 (hc : 0 ≤ C) (mb : Continuous b)
    (hb : ∀ y, |b y| ≤ C * massWeight y) : ContDiff ℝ 1 (rawPotential b) := by
  have hd := raw_differentiable hc mb hb
  refine contDiff_one_iff_fderiv.mpr ⟨hd,?_⟩
  let g := fun k x => -(∫ y, fluxKernel k (x-y) * b y)
  have hg (k : Fin 3) : Continuous (g k) := (flux_continuous mb hb k).neg
  have ht : Continuous (fun x => ∑ i : Fin 3, g i x •
      (ContinuousLinearMap.proj i : Space →L[ℝ] ℝ)) := by fun_prop
  apply ht.congr
  intro x
  have eq (k : Fin 3) : fderiv ℝ (rawPotential b) x (axisStep k) = g k x :=
    ((hd x).hasFDerivAt.hasLineDerivAt (axisStep k)).unique (rawPotential_line hc mb hb x k)
  ext v
  have he : v = ∑ k : Fin 3, v k • axisStep k := by
    ext i
    simp [axisStep,spacePart,basis,Pi.single_apply,Finset.sum_apply]
  conv_rhs => rw [he,map_sum]
  simp [eq,mul_comm]

theorem decay_expansion {B : Dust.Metric} (hc : 0 ≤ C) (hb : DecaySource C B) :
    FarExpansion (poissonMetric B) B :=
  poisson_expansion hc hb fun i j =>
    ((raw_c1 hc (hb i j).1 (hb i j).2).neg.div_const (4*Real.pi)).differentiable one_ne_zero

end Dust.Spectral
