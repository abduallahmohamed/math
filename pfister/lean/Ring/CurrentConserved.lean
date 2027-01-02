import Ring.CurrentPull
import Ring.PiolaTransform
noncomputable section
open Dust.Finite Dust.Clock Dust.RelMotion Real Set Filter Topology
open scoped ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 1800000
variable {δ ε t : ℝ} {W V : XY → XY} {H : XY → Tensor} {f : Dust.Fields}

theorem ChartFields.conserved (h : ChartFields δ ε t W (sectionVelocity W) H f)
    (hd : 0 < δ) (he : ε ∈ Ioc (0:ℝ) (1/24)) (hw : BaselineChart W)
    (hc : CurrentRegular f) (hs : AxialFields f) (x : Space) : f.continuity x = 0 := by
  rcases (h.spatial.sign x).eq_or_lt with hz|hp
  · exact hc.vacuum h.spatial.sign hz.symm
  obtain ⟨a,θ,ha,hx⟩ := (h.spatial.interior x).mp hp
  let p : Space := ![a.1,a.2,θ]
  have hy : tubeMap ε W p = x := hx
  have ha' : rad (p 0,p 1) < 1 := ha
  rw [← hy]
  obtain ⟨hj,hc'⟩ := hc.trace (tubeMap ε W p)
  apply hc'.mpr
  have hdet : (fderiv ℝ (tubeMap ε W) p).det ≠ 0 := by
    rw [tubeMap_det hw]
    have hr : 0 < radiusAt ε W (p 0,p 1) := meridian_positive hw he (by linarith)
    exact neg_ne_zero.mpr (mul_pos (mul_pos hr (sq_pos_of_pos he.1)) (hw.small.positive _)).ne'
  obtain ⟨hv,ht⟩ := labelCurrent_trace δ ε (p:=p) (h.rate_diff hd he hw hc ha'.le)
  have hm : Continuous (fun q : Space => rad (q 0,q 1)) :=
    rad_cont.comp (show Continuous (fun q : Space => (q 0,q 1)) by fun_prop)
  have hP : ContDiffAt ℝ 2 (tubeMap ε W) p := ((tubeMap_smooth hw ε).of_le (by simp)).contDiffAt
  have hdv := piola_transform hP hdet hj hv (by
    filter_upwards [hm.continuousAt.eventually (gt_mem_nhds ha')] with q hq
    exact h.pull_current hd he hw hc hs hq)
  exact (mul_eq_zero.mp (hdv.symm.trans ht)).resolve_left hdet
end Dust.Spectral
