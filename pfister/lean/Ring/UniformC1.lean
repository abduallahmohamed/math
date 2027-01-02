import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Topology.UniformSpace.UniformApproximation

open Filter Topology
namespace Dust.Force

/-- Pass a first parameter derivative to the limit of positive thicknesses.
Only sufficiently thin rings need to have a continuously differentiable field. -/
theorem uniform_c1 {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {s : Set P} {u : ℝ → P → F} {v : P → F} {D : P → P →L[ℝ] F}
    (hs : IsOpen s) (hc : ∀ᶠ ε in 𝓝[>] (0:ℝ), ContDiffOn ℝ 1 (u ε) s)
    (hu : TendstoUniformlyOn u v (𝓝[>] 0) s)
    (hd : TendstoUniformlyOn (fun ε => fderiv ℝ (u ε)) D (𝓝[>] 0) s) :
    ContDiffOn ℝ 1 v s ∧ ∀ y ∈ s, fderiv ℝ v y = D y := by
  have hD : ContinuousOn D s := hd.continuousOn
    (hc.mono fun _ h => h.continuousOn_fderiv_of_isOpen hs le_rfl).frequently
  have hder (y : P) (hy : y ∈ s) : HasFDerivAt v (D y) y := by
    have h : TendstoUniformlyOnFilter (fun ε => fderiv ℝ (u ε)) D (𝓝[>] 0) (𝓝 y) := by
      simpa [hs.nhdsWithin_eq hy] using
        tendstoLocallyUniformlyOn_iff_filter.mp hd.tendstoLocallyUniformlyOn y hy
    refine hasFDerivAt_of_tendstoUniformlyOnFilter (f := u) h ?_
      (eventually_of_mem (hs.mem_nhds hy) fun _ hz => hu.tendsto_at hz)
    filter_upwards [tendsto_fst.eventually hc, tendsto_snd.eventually
      (eventually_of_mem (hs.mem_nhds hy) fun _ hz => hz)] with i hi hz
    exact ((hi.differentiableOn one_ne_zero i.2 hz).differentiableAt (hs.mem_nhds hz)).hasFDerivAt
  have agree : Set.EqOn (fderiv ℝ v) D s := fun y hy => (hder y hy).fderiv
  refine ⟨?_, fun _ hy => agree hy⟩
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by simp, contDiffOn_succ_iff_fderiv_of_isOpen hs,
      contDiffOn_zero]
  exact ⟨fun y hy => (hder y hy).differentiableAt.differentiableWithinAt,
    by simp, hD.congr agree⟩
end Dust.Force
#print axioms Dust.Force.uniform_c1
