import Ring.WeakCut
import Ring.ThinC1

noncomputable section
open MeasureTheory Filter Topology Dust.Force
namespace Dust.Spectral

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {s : Set P}
  {u : ℝ → P → Lp ℝ 2 (diskMeasure 3)} {v : P → Lp ℝ 2 (diskMeasure 3)}

theorem weakCut_c1 (hc : ContDiffOn ℝ 1 v s) :
    ContDiffOn ℝ 1 (weakCut ∘ v) s :=
  weakCut.contDiff.comp_contDiffOn hc

/-- A fixed bounded cutoff transfers uniform convergence of the fields and
their parameter derivatives to the plane. No regularity in thickness is needed. -/
theorem weak_transfer
    (hu : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ x ∈ s, DifferentiableAt ℝ (u ε) x)
    (hv : ∀ x ∈ s, DifferentiableAt ℝ v x)
    (h : TendstoUniformlyOn u v (𝓝[>] 0) s)
    (hd : TendstoUniformlyOn (fun ε => fderiv ℝ (u ε)) (fderiv ℝ v) (𝓝[>] 0) s) :
    TendstoUniformlyOn (fun ε => weakCut ∘ u ε) (weakCut ∘ v) (𝓝[>] 0) s ∧
    TendstoUniformlyOn (fun ε => fderiv ℝ (weakCut ∘ u ε)) (fderiv ℝ (weakCut ∘ v))
      (𝓝[>] 0) s := by
  refine ⟨weakCut.uniformContinuous.comp_tendstoUniformlyOn h, ?_⟩
  have hc := ((ContinuousLinearMap.compL ℝ P _ _)
    weakCut).uniformContinuous.comp_tendstoUniformlyOn hd
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro δ hδ
  filter_upwards [hu, Metric.tendstoUniformlyOn_iff.mp hc δ hδ] with ε he hl
  intro x hx
  rw [(weakCut.hasFDerivAt.comp x (he x hx).hasFDerivAt).fderiv,
    (weakCut.hasFDerivAt.comp x (hv x hx).hasFDerivAt).fderiv]
  exact hl x hx

end Dust.Spectral
#print axioms Dust.Spectral.weak_transfer
#print axioms Dust.Spectral.weakCut_c1
