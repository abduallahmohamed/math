import Ring.ContractCycle
import Ring.CovariantCycle
import Ring.CovariantRicci
import Ring.CovariantSkew
import Ring.CurvatureSkew
import Ring.MetricParallel
import Ring.ParallelRaise
import Ring.TraceDerivative
import Ring.CovariantBase
import Ring.GaugeLower
noncomputable section
open scoped Matrix ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 1400000
variable {F : Dust.Fields}
variable (hg : ∀ i j, ContDiff ℝ ∞ (fun x => F.g x i j))
    (hi : ∀ i j, ContDiff ℝ ∞ (fun x => F.gi x i j))
    (hs : ∀ x i j, F.g x i j = F.g x j i)
    (hinv : ∀ x, F.g x * F.gi x = 1)

include hg hi hs hinv

theorem contracted_low (x : Space) (i : Index) :
    divRow (F.gi x) (fun a => covLow F (ricMat F) a x) i =
      matContract (F.gi x) (covLow F (ricMat F) i x) / 2 := by
  have hp := inverse_parallel hg hi hs hinv
  have hk := covCurv_skew hg hi hp (curvature_skew hg hi hp)
  exact cycle_contraction _ _ (fun a b c => covCurv F a b c x)
    (gi_symmetric hs hinv x) (fun a b => covCurv_ric hg hi hs a b x)
    (fun a b c => hk a b c x) (fun a b c => covCurv_flip F a b c x)
    (fun a b c => covCurv_cycle hg hi hs a b c x) i

theorem traceLift_deriv (i : Index) (x : Space) :
    covUp F (fun y => Matrix.of fun a b => F.traceLift F.ric a b y) i x =
      F.gi x * covLow F (ricMat F) i x * (F.gi x)ᵀ -
        (matContract (F.gi x) (covLow F (ricMat F) i x) / 2) • F.gi x := by
  have hp := inverse_parallel hg hi hs hinv
  have hr := ricMat_smooth hg hi hs
  let A := fun y => F.gi y * ricMat F y * (F.gi y)ᵀ
  let t := fun y => matContract (F.gi y) (ricMat F y)
  have ht : ContDiff ℝ ∞ t :=
    ContDiff.sum fun a _ => ContDiff.sum fun b _ => (hi a b).mul (hr a b)
  have ha (a b : Index) : ContDiff ℝ ∞ (fun y => A y a b) := by
    simp only [A,Matrix.mul_apply,Matrix.transpose_apply]
    exact ContDiff.sum fun j _ => (ContDiff.sum fun k _ =>
      (hi a k).mul (hr k j)).mul (hi b j)
  have he : (fun y => Matrix.of fun a b => F.traceLift F.ric a b y) =
      fun y => A y - (t y / 2) • F.gi y :=
    funext (traceLift_matrix hs hinv F.ric)
  rw [he,covUp_trace hi ha hp ht]
  unfold A t
  rw [cov_raise hi hr hp,partial_contract hi hr hp]

theorem contracted_bianchi (x : Space) (b : Index) :
    F.divUpper (F.traceLift F.ric) b x = 0 := by
  rw [divUpper_matrix]
  simp_rw [traceLift_deriv hg hi hs hinv]
  exact trace_div_cancel (F.gi x) (fun a => covLow F (ricMat F) a x) b
    (gi_symmetric hs hinv x) (contracted_low hg hi hs hinv x)

omit hg hi hs hinv in
theorem TrialData.gauge_conserved {δ ε t : ℝ} {W : Finite.XY → Finite.XY} {U : Metric}
    (d : TrialData δ ε t W U) (hm : MotionLaw δ ε t W U)
    (hr : ReducedLaw (candidate δ ε t W U)) :
    let f := candidate δ ε t W U
    ∀ x b, f.divUpper (f.traceLift f.gaugeCorrection) b x = 0 :=
  d.gauge_of_bianchi hm hr (contracted_bianchi d.metric_smooth
    (metric_inverse_smooth d.metric_smooth d.regular.negative)
    d.regular.symm d.regular.inverse)

end Dust.Spectral
