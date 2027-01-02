import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.Real.Lemmas

noncomputable section
open Filter Topology Set
namespace Dust

/-- The reciprocal of a positive periodic speed has a strictly increasing
primitive onto the whole line. Its inverse parametrizes a complete orbit. -/
theorem exists_clock {f : ℝ → ℝ} (hc : Continuous f) (hp : ∀ t, 0 < f t)
    {P : ℝ} (hP : 0 < P) (hper : Function.Periodic f P) :
    ∃ τ : ℝ → ℝ, τ 0 = 0 ∧ ∀ s, HasDerivAt τ (f (τ s)) s := by
  let g : ℝ → ℝ := fun t => (f t)⁻¹
  have cg : Continuous g := hc.inv₀ (fun t => (hp t).ne')
  have pg : Function.Periodic g P := fun t => congrArg Inv.inv (hper t)
  obtain ⟨_,⟨t,rfl⟩,hmin⟩ := (pg.compact_of_continuous hP.ne' cg).exists_isMinOn
    (range_nonempty g) continuous_id.continuousOn
  have hg (r : ℝ) : 0 < g r := inv_pos.mpr (hp r)
  have hlow (r : ℝ) : g t ≤ g r := hmin (mem_range_self r)
  let T (r : ℝ) := ∫ u in (0:ℝ)..r, g u
  have hT (r : ℝ) : HasDerivAt T (g r) r :=
    intervalIntegral.integral_hasDerivAt_right (cg.intervalIntegrable _ _)
      cg.aestronglyMeasurable.stronglyMeasurableAtFilter cg.continuousAt
  have hzero : T 0 = 0 := by simp [T]
  have hmono : StrictMono T := strictMono_of_deriv_pos fun r => (hT r).deriv.symm ▸ hg r
  have bound : Monotone (fun r => T r - r * g t) := by
    have d (r : ℝ) := (hT r).sub ((hasDerivAt_id' r).mul_const (g t))
    refine monotone_of_deriv_nonneg (fun r => (d r).differentiableAt) ?_
    intro r
    change 0 ≤ deriv (T - fun y => y * g t) r
    rw [(d r).deriv, one_mul]
    exact sub_nonneg.mpr (hlow r)
  have ct : Continuous T := continuous_iff_continuousAt.mpr fun r => (hT r).continuousAt
  have onto : Function.Surjective T := by
    intro s
    have eq := div_mul_cancel₀ s (hg t).ne'
    rcases le_total 0 (s / g t) with h | h
    · have b := bound h
      simp only [eq, hzero, zero_mul, sub_zero] at b
      obtain ⟨r,_,hr⟩ := intermediate_value_Icc h ct.continuousOn
        (show s ∈ Icc (T 0) (T (s / g t)) from
          ⟨hzero.trans_le (by simpa using (le_div_iff₀ (hg t)).mp h), sub_nonneg.mp b⟩)
      exact ⟨r,hr⟩
    · have b := bound h
      simp only [eq, hzero, zero_mul, sub_zero] at b
      obtain ⟨r,_,hr⟩ := intermediate_value_Icc h ct.continuousOn
        (show s ∈ Icc (T (s / g t)) (T 0) from
          ⟨sub_nonpos.mp b, by rw [hzero]; simpa using (div_le_iff₀ (hg t)).mp h⟩)
      exact ⟨r,hr⟩
  let e := StrictMono.orderIsoOfSurjective T hmono onto
  have he (s : ℝ) : T (e.symm s) = s := e.apply_symm_apply s
  refine ⟨e.symm, hmono.injective ((he 0).trans hzero.symm), fun s => ?_⟩
  simpa [g] using HasDerivAt.of_local_left_inverse (e.symm.continuous.continuousAt (x := s))
    (hT (e.symm s)) (hg _).ne' (Eventually.of_forall he)

end Dust
#print axioms Dust.exists_clock
