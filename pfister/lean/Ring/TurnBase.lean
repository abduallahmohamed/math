import Ring.TurnChain
import Ring.TurnPlane
import Ring.TurnPolar
import Ring.TurnEnergy
noncomputable section
open Dust.Finite Dust.Clock MeasureTheory Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 430000
variable {s ε : ℝ} {Y : XY → XY}


theorem turn_base (he : ε ∈ Ioc (0:ℝ) (1/24)) (hy : BaselineChart Y)
    (hs : 0 ≤ s) (χ : TraceCut) : TurnBound ε Y s 0 χ := by
  have hk : IsCompact (tsupport χ.val) := χ.compact
  obtain ⟨m,hm⟩ := (hk.image χ.smooth.continuous.abs).bddAbove
  let M := max m 0
  have hb : ∀ p, |χ.val p| ≤ M := by
    intro p
    by_cases hp : p ∈ tsupport χ.val
    · exact (hm (mem_image_of_mem _ hp)).trans (le_max_left _ _)
    rw [image_eq_zero_of_notMem_tsupport hp,abs_zero]
    exact le_max_right _ _
  let L := M^2 * (2 * Real.pi * 4)
  have hL : 0 ≤ L := by unfold L; positivity
  refine ⟨Real.sqrt (L * (ε^2 * 5)) * ‖planeLower hs‖,by positivity,?_⟩
  intro x f hx hf hc
  obtain ⟨hd,hk'⟩ := turn_smooth he hy χ hf
  obtain ⟨y,hyr⟩ := compact_coeff hd.continuous hk'
  refine ⟨y,hyr,?_⟩
  obtain ⟨g,hg,hgc,hg',hE⟩ := turn_meridian he hy hf.continuous hc
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((planeLower hs).le_opNorm x) (Real.sqrt_nonneg _))
  apply le_of_sq_le_sq _ (by positivity)
  rw [rep_energy hyr,mul_pow,Real.sq_sqrt (by positivity),plane_rep_energy (plane_rep_lower hx hs)]
  simp only [Pi.mul_apply,Function.comp_apply,hg']
  refine (turn_polar hg hgc χ.smooth.continuous
    (fun p hp => χ.zero (fun h => hp.not_gt h.2)) M hb).trans ?_
  rw [mul_assoc L]
  exact mul_le_mul_of_nonneg_left hE hL

end Dust.Spectral.Spatial
