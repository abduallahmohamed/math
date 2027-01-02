import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Topology.UniformSpace.UniformApproximation

open Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace Dust.Spectral

/-- Continuous observations that separate points determine continuity of
a constant-norm Hilbert space orbit. -/
theorem weak_orbit {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : ι → E →L[ℝ] ℝ) (hL : ∀ x : E, (∀ i, L i x = 0) → x = 0)
    (f : ℝ → E) (hn : ∀ θ, ‖f θ‖ = ‖f 0‖)
    (hc : ∀ i, Continuous (fun θ => L i (f θ))) : Continuous f := by
  let S : Submodule ℝ E := {
    carrier := {x | Continuous (fun θ => ⟪x, f θ⟫_ℝ)}
    zero_mem' := by simp; exact continuous_const
    add_mem' := by
      intro x y hx hy
      simp only [Set.mem_ofPred_eq,inner_add_left] at *
      exact hx.add hy
    smul_mem' := by
      intro c x hx
      simp only [Set.mem_ofPred_eq,real_inner_smul_left] at *
      exact continuous_const.mul hx }
  have hs : IsClosed (S : Set E) := by
    apply IsSeqClosed.isClosed
    intro x p hx ht
    have hu : TendstoUniformly (fun n θ => ⟪x n, f θ⟫_ℝ)
        (fun θ => ⟪p, f θ⟫_ℝ) atTop := by
      apply Metric.tendstoUniformly_iff.mpr
      intro ε hε
      have hv : Tendsto (fun n => ‖p - x n‖ * ‖f 0‖) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := p) |>.sub ht).norm.mul_const ‖f 0‖
      filter_upwards [hv.eventually (gt_mem_nhds hε)] with n h
      intro θ
      rw [dist_eq_norm,← inner_sub_left]
      exact (norm_inner_le_norm _ _).trans_lt (by rw [hn θ]; exact h)
    exact hu.continuous (Eventually.of_forall hx).frequently
  have : CompleteSpace S := hs.completeSpace_coe
  have htop : S = ⊤ := by
    apply Submodule.orthogonal_eq_bot_iff.mp
    apply (Submodule.eq_bot_iff Sᗮ).mpr
    intro x hx
    apply hL
    intro i
    let y := (InnerProductSpace.toDual ℝ E).symm (L i)
    have hy : y ∈ S := by
      change Continuous (fun θ => ⟪y, f θ⟫_ℝ)
      simpa only [y,InnerProductSpace.toDual_symm_apply] using hc i
    simpa only [y,InnerProductSpace.toDual_symm_apply] using
      (S.mem_orthogonal x).mp hx y hy
  rw [continuous_iff_continuousAt]
  intro θ
  have hw : Continuous (fun t => ⟪f θ, f t⟫_ℝ) :=
    show f θ ∈ S from htop.symm ▸ Submodule.mem_top
  have hd : Continuous (fun t => ‖f t - f θ‖) := by
    have he (t : ℝ) : ‖f t - f θ‖ =
        Real.sqrt (‖f 0‖^2 - 2*⟪f θ, f t⟫_ℝ + ‖f θ‖^2) := by
      rw [← hn t,real_inner_comm,← norm_sub_sq_real,Real.sqrt_sq (norm_nonneg _)]
    simp_rw [he]
    exact Real.continuous_sqrt.comp ((continuous_const.sub
      (continuous_const.mul hw)).add continuous_const)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa using hd.continuousAt (x := θ) |>.tendsto

end Dust.Spectral
#print axioms Dust.Spectral.weak_orbit
