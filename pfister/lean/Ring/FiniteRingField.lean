import Ring.DiskEverywhere
import Ring.ForceLabel

open MeasureTheory Dust.Finite Dust.Clock Set
namespace Dust.Spectral.Spatial

/-- The extension of the displacement outside the label disk contributes no force. -/
theorem ringField_agree {W Y : XY → XY} (ε : ℝ) (h : EqOn W Y (closedRegion 2)) :
    EqOn (ringField ε W) (ringField ε Y) (closedRegion 2) := by
  intro p hp
  have hd : EqOn (deform W) (deform Y) (closedRegion 2) := by
    intro q hq
    rw [deform,deform,h hq]
  have component (a b : ℝ) :
      signedField W (closedRegion (3/2)) density (radialPart ε a b) (deform W p) =
      signedField Y (closedRegion (3/2)) density (radialPart ε a b) (deform Y p) := by
    rw [force_label,force_label]
    apply integral_congr_ae
    filter_upwards with q
    by_cases hz : density q = 0
    · rw [hz,zero_mul,zero_mul]
    have hq : q ∈ closedRegion 2 := by
      have hk : q.1^2+q.2^2 ≤ (3/2:ℝ)^2 := density_support (Function.mem_support.mpr hz)
      change q.1^2+q.2^2 ≤ (2:ℝ)^2
      linarith
    simp only [radiusAt,hd hp,hd hq]
  exact Prod.ext (component 1 0) (component 0 1)

theorem disk_ae_eq {f g : XY → XY} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ᵐ x ∂volume, x ∈ closedRegion 2 → f x = g x) :
    EqOn f g (closedRegion 2) :=
  disk_everywhere hf.continuousOn hg.continuousOn h

end Dust.Spectral.Spatial
