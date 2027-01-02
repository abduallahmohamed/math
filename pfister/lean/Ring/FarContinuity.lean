import Ring.FarCoefficient

noncomputable section
open Dust.Finite Filter Topology MeasureTheory Set
namespace Dust.Spectral

variable {ε : ℝ} {W : XY → XY} {B : ℝ → Metric} {bound : Space → ℝ}

/-- Only spatial diagonal entries enter the mass coefficient. The bound and
measurability need hold only for sufficiently small positive strengths. -/
theorem farMass_positive_dominated (he : ε ∈ Ioc (0:ℝ) (1/24)) (hw : BaselineChart W)
    (hi : Integrable bound)
    (hm : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ i : Fin 3,
      AEStronglyMeasurable (fun x => B d x i.succ i.succ) volume)
    (hb : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ i : Fin 3, ∀ᵐ x,
      |B d x i.succ i.succ| ≤ bound x)
    (hl : ∀ i : Fin 3, ∀ x, Tendsto (fun d => B d x i.succ i.succ)
      (𝓝[>] (0:ℝ)) (𝓝 (sourceLimit ε W x i.succ i.succ))) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < farMass (B d) := by
  apply farMass_positive he hw
  intro i
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun d x => B d x i.succ i.succ)
    (f := fun x => sourceLimit ε W x i.succ i.succ)
    bound (hm.mono fun _ h => h i) ?_ hi (Eventually.of_forall (hl i))
  filter_upwards [hb] with d h
  simpa only [Real.norm_eq_abs] using h i

end Dust.Spectral
