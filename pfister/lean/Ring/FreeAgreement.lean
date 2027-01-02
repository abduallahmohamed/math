import Ring.FreeLaw
noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
open Dust.RelMotion
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
variable {δ ε t : ℝ} {W Y V : XY → XY} {wgt : XY → ℝ} {H : Metric}

theorem independent_agree {Z : XY → XY} (hw : ChartOK W) (hy : ChartOK Y)
    (hc : EqOn W Y (closedRegion 2)) (hv : EqOn V Z (closedRegion 2))
    (hs : Function.support wgt ⊆ closedRegion (3/2))
    (δ ε t : ℝ) (H : Metric) :
    independentMatter δ ε t W V wgt H = independentMatter δ ε t Y Z wgt H := by
  funext x
  let q := sectionAt ε x
  let a := undo W q
  let b := undo Y q
  have ha : deform W a = q := Function.rightInverse_invFun hw.1.2 q
  have hb : deform Y b = q := Function.rightInverse_invFun hy.1.2 q
  have hd (z : XY) (hz : wgt z ≠ 0) : rad z < 2 := by
    have hh := (arc_disk (x:=z) (by norm_num : (0:ℝ) ≤ 3/2)).mp (hs hz)
    linarith
  have hg (z : XY) (hz : rad z < 2) : deform W =ᶠ[𝓝 z] deform Y := by
    filter_upwards [rad_cont.continuousAt.eventually (gt_mem_nhds hz)] with u hu
    exact congrArg (u + ·) (hc ((arc_disk (by norm_num)).mpr hu.le))
  by_cases hn : wgt a = 0
  · have hz : wgt b = 0 := by
      by_contra h
      have eq := hw.1.1 (ha.trans ((hg b (hd b h)).self_of_nhds.trans hb).symm)
      exact h (eq ▸ hn)
    rw [independent_zero _ _ _ _ _ _ _ _ hn,independent_zero _ _ _ _ _ _ _ _ hz]
  have he := hg a (hd a hn)
  have eq : undo Y (sectionAt ε x) = a := hy.1.1 (hb.trans (ha.symm.trans he.self_of_nhds))
  unfold independentMatter
  rw [eq,show undo W (sectionAt ε x) = a from rfl]
  simp only [onRing,Function.comp_apply,radiusAt,atMeridian,areaAt,
    hv ((arc_disk (x:=a) (by norm_num)).mpr (hd a hn).le),he.self_of_nhds,he.fderiv_eq (𝕜:=ℝ)]

end Dust.Spectral.Spatial
