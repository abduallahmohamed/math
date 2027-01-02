import Ring.CurrentBase
noncomputable section
open Dust.Finite Dust.Clock Dust.RelMotion Real Set Filter Topology
open scoped ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 1800000
variable {δ ε t : ℝ} {W V : XY → XY} {H : XY → Tensor} {f : Dust.Fields}

def lapVector (δ ε : ℝ) (b : XY → ℝ) (a : XY) : Space :=
  ![δ * √(speedSq a) / ε * (-a.2),δ * √(speedSq a) / ε * a.1,δ * b a]

lemma tubeMap_lap (hw : BaselineChart W) (δ : ℝ) (he : 0 < ε) (b : XY → ℝ) (p : Space) :
    let a := (p 0,p 1)
    fderiv ℝ (tubeMap ε W) p (lapVector δ ε b a) =
      spin (p 2) (localFlow δ (radiusAt ε W a) (b a) (sectionVelocity W a)) := by
  intro a
  rw [tubeMap_deriv hw]
  have h : ((lapVector δ ε b a) 0,(lapVector δ ε b a) 1) =
      (δ * √(speedSq a) / ε) • (-a.2,a.1) := rfl
  dsimp only
  rw [h,map_smul]
  congr 1
  ext i
  fin_cases i <;> simp [localFlow,lapVector,sectionVelocity,a] <;> field_simp

theorem ChartFields.pull_current (h : ChartFields δ ε t W (sectionVelocity W) H f)
    (hd : 0 < δ) (he : ε ∈ Ioc (0:ℝ) (1/24)) (hw : BaselineChart W)
    (hc : CurrentRegular f) (hs : AxialFields f) {p : Space} (ha : rad (p 0,p 1) < 1) :
    (fderiv ℝ (tubeMap ε W) p).det • massCurrent f (tubeMap ε W p) =
      fderiv ℝ (tubeMap ε W) p (labelCurrent δ ε (fieldRate δ ε W f) p) := by
  let a := (p 0,p 1)
  have hl : labelCurrent δ ε (fieldRate δ ε W f) p =
      (-(δ^2/2) * Dust.Clock.density a) • lapVector δ ε (fieldRate δ ε W f) a := rfl
  rw [hl,map_smul,tubeMap_lap hw δ he.1 _ p,h.current_spin hd he hw hs ha,
    tubeMap_det hw,smul_smul]
  congr 1
  rw [neg_mul,mul_comm,h.integrand he hw hc ha.le,neg_mul]
end Dust.Spectral
