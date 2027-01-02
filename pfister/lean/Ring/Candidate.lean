import Ring.VelocityExtension
import Ring.MetricInverse
import Ring.MetricNegative
noncomputable section
open Dust.Finite Dust.Clock Dust.RelMotion Real Set Filter Topology
open scoped ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 1800000
variable {δ ε t : ℝ} {W V : XY → XY} {H : XY → Tensor} {f : Dust.Fields}

variable {U : Metric}

def onRing (ε : ℝ) (W : XY → XY) (U : Metric) := U ∘ atMeridian ε W

def trialMetric (δ : ℝ) (U : Metric) : Metric := fun x => perturbed δ (U x)

def ringVelocity (δ ε t : ℝ) (W : XY → XY) (U : Metric) (a : XY) : Vec :=
  fourVelocity δ (radiusAt ε W a) (√(t/ε)) (sectionVelocity W a) (onRing ε W U a)

def candidate (δ ε t : ℝ) (W : XY → XY) (U : Metric) : Dust.Fields where
  g := trialMetric δ U
  gi := fun x => (trialMetric δ U x)⁻¹
  rho := spatialDensity ε (revolve ε (undo W))
    (labelRest δ ε t (radiusAt ε W) (areaAt W) (sectionVelocity W) (onRing ε W U))
  u := extendVelocity ε W (ringVelocity δ ε t W U)

structure TrialData (δ ε t : ℝ) (W : XY → XY) (U : Metric) : Prop where
  strength : 0 < δ
  width : ε ∈ Ioc (0:ℝ) (1/24)
  spinPos : 0 < t
  chart : BaselineChart W
  reflect : ∀ p, W (verticalFlip p) = verticalFlip (W p)
  smooth : ∀ i j, ContDiff ℝ ∞ (fun x => U x i j)
  symmetric : ∀ x i j, U x i j = U x j i
  small : ∀ x i j, |trialMetric δ U x i j - Dust.flat i j| ≤ 1/8
  axial : ∀ θ x v w, pairing (trialMetric δ U (spin θ x)) (liftSpin θ v) (liftSpin θ w) =
    pairing (trialMetric δ U x) v w
  clock : ∀ a ∈ closedRegion 2,
    ClockRegion δ (radiusAt ε W a) (sectionVelocity W a) (onRing ε W U a)

lemma radiusAt_smooth (hw : BaselineChart W) (ε : ℝ) :
    ContDiff ℝ ∞ (radiusAt ε W) := by
  have hx : ContDiff ℝ ∞ (deform W) := contDiff_id.add hw.smooth
  exact contDiff_const.add (contDiff_const.mul hx.fst)

lemma areaAt_smooth (hw : BaselineChart W) : ContDiff ℝ ∞ (areaAt W) := by
  have hx : ContDiff ℝ ∞ (deform W) := contDiff_id.add hw.smooth
  have hc (v : XY) : ContDiff ℝ ∞ (fun p => fderiv ℝ (deform W) p v) :=
    (hx.fderiv_right (by simp)).clm_apply contDiff_const
  unfold areaAt
  simp only [det_xy]
  exact ((hc _).fst.mul (hc _).snd).sub ((hc _).fst.mul (hc _).snd)

variable (d : TrialData δ ε t W U)
include d
lemma TrialData.ring_smooth (i j : Index) : ContDiff ℝ ∞ (fun a => onRing ε W U a i j) := by
  have hx : ContDiff ℝ ∞ (deform W) := contDiff_id.add d.chart.smooth
  have hm : ContDiff ℝ ∞ (atMeridian ε W) := by
    rw [contDiff_pi]
    intro k
    fin_cases k <;> simp [atMeridian] <;> fun_prop
  exact (d.smooth i j).comp hm

theorem TrialData.matching :
    ChartFields δ ε t W (sectionVelocity W) (onRing ε W U) (candidate δ ε t W U) := by
  have hm (a : XY) (ha : a ∈ closedRegion 2) :
      MatterRegion δ (radiusAt ε W a) ε (areaAt W a) (sectionVelocity W a) (onRing ε W U a) := by
    refine ⟨d.clock a ha,close_det_neg (d.small (atMeridian ε W a)),?_,d.width.1,
      d.chart.small.positive a⟩
    apply meridian_positive d.chart d.width
    change a.1^2+a.2^2 ≤ 2^2 at ha
    exact sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  have hl := label_matter d.width.1 d.spinPos (radiusAt_smooth d.chart ε)
    (areaAt_smooth d.chart) (sectionVelocity_smooth d.chart.smooth) d.ring_smooth
    (fun a _ => d.symmetric (atMeridian ε W a)) hm
  have hs := matter_from_labels d.width d.strength.ne' d.chart d.reflect hl
  exact ⟨⟨hl,hs,dust_tube d.width d.strength d.chart hs⟩,rfl,fun _ _ => rfl,
    fun _ ha => extendVelocity_base d.width d.chart _ ha⟩
end Dust.Spectral
