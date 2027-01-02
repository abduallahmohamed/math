import Ring.NewtonBranch
noncomputable section
open Dust.Finite Dust.Clock MeasureTheory Set
namespace Dust.Spectral
set_option maxHeartbeats 800000

/-- Translate the source by the target so the only singularity is fixed at zero. -/
theorem shifted_integral {u : XY → XY} {U : XY → Scalar} {C : ℝ}
    (hm : ∀ p, Measurable (fun q => sample (deform u) U q p))
    (hb : ∀ x ∈ closedRegion 2, ∀ z : XY, z ≠ 0 →
      ‖density (x-z) * sample (deform u) U (x-z) (deform u x)‖ ≤ C * invRadius 0 z)
    (hc : ∀ z : XY, z ≠ 0 → ContinuousOn (fun x =>
      density (x-z) * sample (deform u) U (x-z) (deform u x)) (closedRegion 2)) :
    (∀ x ∈ closedRegion 2, Integrable (fun y =>
      density y * sample (deform u) U y (deform u x))) ∧
    ContinuousOn (fun x => signedField u (closedRegion (3/2)) density U (deform u x))
      (closedRegion 2) := by
  let G := fun x y => density y * sample (deform u) U y (deform u x)
  let F := fun x z => G x (x-z)
  have hg (x : XY) : Measurable (G x) := Clock.density_smooth.continuous.measurable.mul (hm _)
  have hf (x : XY) : Measurable (F x) := (hg x).comp (measurable_const.sub measurable_id)
  have hs (x : XY) : Function.support (G x) ⊆ closedRegion (3/2) := by
    intro y hy
    apply density_support
    intro hz
    exact hy (by simp [G,hz])
  have ht (x : XY) (hx : x ∈ closedRegion 2) : Function.support (F x) ⊆ closedRegion 4 := by
    intro z hz
    have hy := hs x (show x-z ∈ Function.support (G x) from hz)
    change x.1^2+x.2^2 ≤ (2:ℝ)^2 at hx
    change (x.1-z.1)^2+(x.2-z.2)^2 ≤ (3/2:ℝ)^2 at hy
    change z.1^2+z.2^2 ≤ (4:ℝ)^2
    nlinarith [sq_nonneg (2*x.1-z.1),sq_nonneg (2*x.2-z.2)]
  have hi := (invRadius_L1 (by norm_num : (0:ℝ) < 4)
    (show (0:XY) ∈ closedRegion 4 by change (0:ℝ)^2+0^2 ≤ 4^2; norm_num)).1.const_mul C
  have hn := ae_restrict_of_ae (s:=closedRegion 4) (Measure.ae_ne volume (0:XY))
  have hd (x : XY) (hx : x ∈ closedRegion 2) :
      ∀ᵐ z ∂volume.restrict (closedRegion 4), ‖F x z‖ ≤ C * invRadius 0 z :=
    hn.mono (hb x hx)
  have hI (x : XY) (hx : x ∈ closedRegion 2) : Integrable (G x) := by
    apply ((volume.measurePreserving_sub_left x).integrable_comp (hg x).aestronglyMeasurable).mp
    apply (integrableOn_iff_integrable_of_support_subset (ht x hx)).mp
    exact hi.mono' (hf x).aestronglyMeasurable (hd x hx)
  refine ⟨hI,ContinuousOn.congr (f := fun x => ∫ z in closedRegion 4, F x z) ?_ ?_⟩
  · exact continuousOn_of_dominated (fun x _ => (hf x).aestronglyMeasurable) hd hi (hn.mono hc)
  intro x hx
  dsimp only
  rw [signedField_integral (measurableSet_closedRegion (3/2)) Clock.density_smooth.continuous.measurable
    _ _ (hI x hx).integrableOn]
  change (∫ y in closedRegion (3/2), G x y) = _
  rw [← integral_indicator (measurableSet_closedRegion _),indicator_eq_self.mpr (hs x),
    ← integral_indicator (measurableSet_closedRegion _),indicator_eq_self.mpr (ht x hx)]
  exact (integral_sub_left_eq_self _ _ x).symm

end Dust.Spectral
