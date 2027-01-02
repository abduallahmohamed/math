import Ring.TraceEnergy
import Ring.TracePlane
import Ring.TracePolar
import Ring.TraceChain
import Ring.LocalDerivative
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 280000

open Filter Topology
variable {s : ℝ}

theorem trace_base (hs : 1 ≤ s) (χ : TraceCut) : TraceBound s 0 χ := by
  have hk : IsCompact (tsupport χ.val) := χ.compact
  obtain ⟨m,hm⟩ := (hk.image χ.smooth.continuous.abs).bddAbove
  let M := max m 0
  have hb : ∀ p, |χ.val p| ≤ M := by
    intro p
    by_cases hp : p ∈ tsupport χ.val
    · exact (hm (Set.mem_image_of_mem _ hp)).trans (le_max_left _ _)
    rw [image_eq_zero_of_notMem_tsupport hp,abs_zero]
    exact le_max_right _ _
  let A := lower (by linarith : 0 ≤ s)
  let B := (lower (by linarith : 0 ≤ s-1)).comp (diff s 1)
  let L := M^2 * (2 * Real.pi * 4)
  have hL : 0 ≤ L := by unfold L; positivity
  refine ⟨Real.sqrt (L * (‖A‖^2 + ‖B‖^2)),by positivity,?_⟩
  intro x f hx hf hc
  obtain ⟨hd,hk'⟩ := trace_smooth χ hf
  obtain ⟨y,hy⟩ := compact_coeff hd.continuous hk'
  refine ⟨y,hy,?_⟩
  have h1 : ContDiff ℝ 1 f := hf.of_le (by simp)
  have ha : LocalRep 0 (A x) f := rep_lower hx _
  have hB : LocalRep 0 (B x) (partialD (1 : Fin 3).succ f) :=
    rep_lower (rep_diff hx h1 hc 1) _
  apply le_of_sq_le_sq _ (by positivity)
  rw [rep_energy hy,mul_pow, Real.sq_sqrt (by positivity)]
  refine (polar_energy hf.continuous hc χ.smooth.continuous
    (fun p hp => χ.zero (fun h => hp.not_gt h.2)) M hb).trans ?_
  rw [mul_assoc L,add_mul,← mul_pow,← mul_pow]
  apply mul_le_mul_of_nonneg_left _ hL
  refine (plane_energy h1 hc).trans ?_
  rw [← rep_energy ha,← rep_energy hB]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm x) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm x) 2)

end Dust.Spectral.Spatial
