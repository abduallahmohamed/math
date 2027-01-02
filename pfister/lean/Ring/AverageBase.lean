import Ring.AverageEnergy
import Ring.FiberEnergy
import Ring.AverageChain
import Ring.PlaneCompactGain
import Ring.LocalDerivative
noncomputable section
open Dust.Finite Dust.Clock MeasureTheory Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 430000
variable {s ε : ℝ} {Y : XY → XY}

def AverageBound (ε : ℝ) (Y : XY → XY) (s t : ℝ) (χ : AvgCut) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Coeff) (f : Space → ℝ), LocalRep s x f →
    ContDiff ℝ ∞ f → HasCompactSupport f →
    ∃ y : Spectral.Coeff, PlaneRep t y (fiberAvg ε Y χ f) ∧ ‖y‖ ≤ C * ‖x‖

theorem avg_base (he : ε ∈ Ioc (0:ℝ) (1/24)) (hy : BaselineChart Y) (hs : 0 ≤ s)
    (χ : AvgCut) : AverageBound ε Y s 0 χ := by
  obtain ⟨M,hM,h⟩ := avg_change_energy he hy χ
  refine ⟨Real.sqrt (2 * M) * ‖lower hs‖,by positivity,?_⟩
  intro x f hx hf hk
  obtain ⟨hd,hc⟩ := avg_smooth ε hy χ hf
  obtain ⟨y,hy'⟩ := plane_compact_coeff hd.continuous hc
  refine ⟨y,hy',?_⟩
  let g := χ.val * (f ∘ avgPoint ε Y)
  have hg : Continuous g := χ.smooth.continuous.mul (hf.continuous.comp
    (avgPoint_smooth ε hy).continuous)
  have hz (p : XY × ℝ) (hp : p ∉ avgRegion) : g p = 0 := by
    have he' : χ.val p = 0 := image_eq_zero_of_notMem_tsupport (fun h => hp (χ.supp h))
    simp [g,he']
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((lower hs).le_opNorm x) (Real.sqrt_nonneg _))
  apply le_of_sq_le_sq _ (by positivity)
  rw [plane_rep_energy hy',mul_pow,Real.sq_sqrt (by positivity),rep_energy (rep_lower hx hs),mul_assoc]
  exact (fiber_energy hg χ.compact.mul_right hz).trans
    (mul_le_mul_of_nonneg_left (h f hf.continuous hk) (by norm_num))

end Dust.Spectral.Spatial
