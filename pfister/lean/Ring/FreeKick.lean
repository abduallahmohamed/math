import Ring.FreeSourceShift
noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
open Dust.RelMotion
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
variable {δ ε t : ℝ} {W Y V : XY → XY} {wgt : XY → ℝ} {H : Metric}

def independentKick (δ ε t : ℝ) (W V : XY → XY) (H : Metric) (a : XY) : XY :=
  let x := atMeridian ε W a
  let b := rateAt δ (radiusAt ε W a) (Real.sqrt (t/ε)) (V a) (H x)
  force H (trialMetric δ H x)⁻¹ x ε δ (radiusAt ε W a) b (V a)

theorem free_kick_shift {b : ℝ} {bb : 1 < b-1} {U : XY → XY} {a p : XY} {q : FreeArgs bb}
    (hu : EqOn U Y (closedRegion 2)) (hq : FreeTrace bb U p q)
    (hc : EqOn W (freePosition bb q) (closedRegion 2))
    (ha : rad a < 2) (hp : rad (a+p) < 2) (δ ε t : ℝ) (H : Metric) :
    independentKick δ ε t W (freeVelocity bb q) H a = kickForce δ ε t Y H 0 (a+p) := by
  have hd : a ∈ closedRegion 2 := (arc_disk (by norm_num)).mpr ha.le
  have hg : deform U =ᶠ[𝓝 (a+p)] deform Y := by
    filter_upwards [rad_cont.continuousAt.eventually (gt_mem_nhds hp)] with z hz
    exact congrArg (z + ·) (hu ((arc_disk (by norm_num)).mpr hz.le))
  have hx : deform W a = deform Y (a+p) :=
    (congrArg (a + ·) (hc hd)).trans ((hq.1 a hd).trans hg.self_of_nhds)
  have hv : freeVelocity bb q a = sectionVelocity Y (a+p) :=
    (hq.2.2 a hd).trans (by rw [sectionVelocity,sectionVelocity,hg.fderiv_eq (𝕜:=ℝ)])
  simp only [independentKick,kickForce,hv,add_zero,radiusAt,atMeridian,hx]

end Dust.Spectral.Spatial
