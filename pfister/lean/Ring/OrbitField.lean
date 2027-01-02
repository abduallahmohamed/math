import Ring.ArcWindow
import Ring.RegularMotion

noncomputable section
open Dust.Finite Dust.Clock Dust.Spin Set
open scoped ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096

def orbitField (δ ε t : ℝ) (U : Metric) (r : ℝ) (z : OrbitState) : OrbitState :=
  let R := 1 + ε * z.1.1
  let x : Space := ![R,0,ε * z.1.2]
  let V := Real.sqrt (speedSq (r,0)) • z.2
  let b := RelMotion.rateAt δ R (Real.sqrt (t/ε)) V (U x)
  (z.2,-(speedSq (r,0))⁻¹ • RelMotion.force U (trialMetric δ U x)⁻¹ x ε δ R b V)

theorem orbitField_deriv {δ ε t : ℝ} {U : Metric} {u : XY → XY}
    (hu : ContDiff ℝ 2 u) (hb : ∀ p ∈ closedRegion 2, regularMotion δ ε t u U p = 0)
    (r : CollarRadius) (s : ℝ) :
    HasDerivAt (fullState u r.val) (orbitField δ ε t U r.val (fullState u r.val s)) s := by
  let X := deform u
  let p := turnXY s (r.val,0)
  have hx : ContDiff ℝ 2 X := contDiff_id.add hu
  have dx := (hx.differentiable (by norm_num) p).hasFDerivAt
  have hv : velocity X p = fderiv ℝ X p (-p.2,p.1) := by
    unfold velocity turnD
    rw [dx.fst.fderiv,dx.snd.fderiv]
    rfl
  have hr : r.val ∈ Ioc (0:ℝ) 2 := ⟨by linarith [(arc_radius r).1],(arc_radius r).2⟩
  have h := hb p (turned_mem hr s)
  have hp : speedSq p = speedSq (r.val,0) := by rw [speedSq,rad_turnXY]; rfl
  have hV : sectionVelocity u p = Real.sqrt (speedSq (r.val,0)) • velocity X p := by
    rw [sectionVelocity,hp,hv]
  unfold regularMotion at h
  dsimp only at h
  rw [hp,hV] at h
  have ha : turnAccel X p = (orbitField δ ε t U r.val (fullState u r.val s)).2 := by
    have e := congrArg (fun v : XY => (speedSq (r.val,0))⁻¹ • v) (eq_neg_of_add_eq_zero_left h)
    rw [inv_smul_smul₀ (clock_positive (r.val,0)).ne',smul_neg,← neg_smul] at e
    exact e
  have hd : HasDerivAt (fun v => X (turnXY v (r.val,0))) (velocity X p) s :=
    (turnD_lap (hx.fst.of_le (by norm_num)) r.val s).prodMk
      (turnD_lap (hx.snd.of_le (by norm_num)) r.val s)
  have hf : HasDerivAt (fullState u r.val) (velocity X p,turnAccel X p) s :=
    hd.prodMk ((turnD_lap (turnD_c1 hx.fst) r.val s).prodMk
      (turnD_lap (turnD_c1 hx.snd) r.val s))
  rw [ha] at hf
  exact hf

end Dust.Spectral
