import Ring.ArcInverse
noncomputable section
open Dust.Finite Set Filter Topology
namespace Dust.Spectral

/-- A single tolerance works for every radius. The coefficient error is measured
pointwise on the closed half-turn, before applying the primitive. -/
theorem arc_stable :
    ∃ J : ArcPath →L[ℝ] ArcPath,
      (∀ (f : ArcPath) (t : ArcTime), (J f) t = ∫ s in (0:ℝ)..t.val, pathExtend f s) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ M : ArcPath →L[ℝ] ArcPath,
        (∀ (f : ArcPath) (t : ArcTime),
          ‖M f t - vacuumODE t.val (f t)‖ ≤ δ * ‖f t‖) →
        (arcSystem J M).IsInvertible := by
  obtain ⟨J,L,hj,hl,T,hT⟩ := arc_inverse
  have hi : (arcSystem J L).IsInvertible := ⟨T,ContinuousLinearMap.ext hT⟩
  have hc : Continuous (arcSystem J) := by
    let P := ContinuousLinearMap.fst ℝ ArcPath XY
    let I := ContinuousLinearMap.inl ℝ ArcPath XY
    have he : arcSystem J = fun M => arcSystem J 0 - I.comp (J.comp (M.comp P)) := by
      funext M
      apply ContinuousLinearMap.ext
      intro x
      change (x.1 - arcLaunch x.2 - J (M x.1),arcGate x.1) =
        (x.1 - arcLaunch x.2 - J 0,arcGate x.1) - (J (M x.1),(0 : XY))
      simp
    rw [he]
    fun_prop
  obtain ⟨r,hr,h⟩ := (Metric.eventually_nhds_iff (x := L)).mp
    ((hc.tendsto L).eventually hi.eventually_nhds)
  refine ⟨J,hj,r/2,half_pos hr,?_⟩
  intro M hm
  apply h
  rw [_root_.dist_eq_norm M L]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (half_pos hr).le ?_)
    (half_lt_self hr)
  intro f
  apply (ContinuousMap.norm_le _ (mul_nonneg (half_pos hr).le (norm_nonneg f))).mpr
  intro t
  change ‖M f t - L f t‖ ≤ _
  rw [hl]
  exact (hm f t).trans (mul_le_mul_of_nonneg_left (f.norm_coe_le_norm t) (half_pos hr).le)
end Dust.Spectral
