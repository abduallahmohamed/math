import Ring.FreeCovariance
import Ring.FreeTrace
noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
open Dust.RelMotion
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 4096
variable {δ ε t : ℝ} {W Y V : XY → XY} {wgt : XY → ℝ} {H : Metric}

variable {b : ℝ}

def freePosition (bb : 1 < b-1) (q : FreeArgs bb) :=
  vectorValue (show 1 < b by linarith) (diskArgs bb q.1).1

def freeVelocity (bb : 1 < b-1) (q : FreeArgs bb) :=
  vectorValue (show 1 < b by linarith) q.2

def freeWeight (bb : 1 < b-1) (q : FreeArgs bb) := weightValue bb (diskArgs bb q.1).2

variable {bb : 1 < b-1} {q : FreeArgs bb} {U : XY → XY} {p : XY}

theorem free_source_shift (he : ε ∈ Ioc (0:ℝ) (1/24)) (hw : ChartOK W) (hy : ChartOK Y)
    (hu : EqOn U Y (closedRegion 2)) (hq : FreeTrace bb U p q)
    (hc : EqOn W (freePosition bb q) (closedRegion 2)) (hp : rad p ≤ 1/2)
    (δ t : ℝ) (H : Metric) :
    independentMatter δ ε t W (freeVelocity bb q) (freeWeight bb q) H =
      spatialMatterRhs δ ε t Y H := by
  rw [← independent_graph he hy δ t H,show freeWeight bb q = (fun a => density (a+p)) from funext hq.2.1]
  refine independent_translate hw hy p ?_ δ ε t H
  intro a ha
  have h₁ : rad (a+p) < 1 := lt_of_not_ge fun h => ha (normalizedWeight_spec.1.vacuum _ h)
  have h₂ : rad a ≤ 3/2 :=
    (arc_disk (by norm_num : (0:ℝ) ≤ 3/2)).mp (density_shift_support hp ha)
  have h₃ : a ∈ closedRegion 2 := (arc_disk (by norm_num : (0:ℝ) ≤ 2)).mpr (by linarith)
  have hg := chart_germ hu h₁
  constructor
  · have ht : Tendsto (fun x : XY => x+p) (𝓝 a) (𝓝 (a+p)) :=
      (continuous_id.add continuous_const).tendsto _
    filter_upwards [ht.eventually hg,rad_cont.continuousAt.eventually
      (gt_mem_nhds (show rad a < 2 by linarith))] with x hx hr
    have hd := (arc_disk (x:=x) (by norm_num : (0:ℝ) ≤ 2)).mpr hr.le
    exact (congrArg (x + ·) (hc hd)).trans ((hq.1 x hd).trans hx)
  · exact (hq.2.2 a h₃).trans (by rw [sectionVelocity,sectionVelocity,hg.fderiv_eq (𝕜:=ℝ)])

end Dust.Spectral.Spatial
