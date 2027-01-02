import Ring.KickSmall
import Ring.OrbitChain
import Ring.KickTube
noncomputable section
open Dust.Finite Dust.Clock MeasureTheory Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 430000
variable {s ε : ℝ} {Y : XY → XY}

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 850000

theorem orbit_split {δ t r : ℝ} {U : Metric} {W w X : XY → XY} {p : XY}
    (hb : ∀ q ∈ closedRegion 2, regularMotion δ ε t W U q = 0)
    (hu : ContDiff ℝ 2 W) (hw : ContDiff ℝ 1 w) (hx : ContDiff ℝ 2 X)
    (he : EqOn W X (closedRegion 2))
    (hg : EqOn (turnAccel (deform W)) (fun y => w y - y) (closedRegion 2))
    (hp : p ∈ closedRegion 2)
    (hf : DifferentiableAt ℝ (orbitField δ ε t U r) (orbitInput r W p)) :
    let L := fderiv ℝ (orbitField δ ε t U r) (orbitInput r W p)
    let D := (ContinuousLinearMap.snd ℝ XY XY).comp L
    let A := kickBlock r (kickForce δ ε t W U) p
    (∀ v, (L v).1 = v.2) ∧ D.comp (ContinuousLinearMap.inr ℝ XY XY) = A ∧
      (D.comp (ContinuousLinearMap.inl ℝ XY XY)).comp (fderiv ℝ (deform X) p) =
        fderiv ℝ (fun y : XY => (speedSq (r,0))⁻¹ • (speedSq y • (w y - y))) p -
          A.comp (velocityBlock r W p) := by
  intro L D A
  have hA : D.comp (ContinuousLinearMap.inr ℝ XY XY) = A := kick_derivative hf
  refine ⟨?_,hA,?_⟩
  · have h₁ : HasFDerivAt (fun z : OrbitState => z.2)
        ((ContinuousLinearMap.fst ℝ XY XY).comp L) (orbitInput r W p) :=
      hf.hasFDerivAt.fst
    exact fun v => DFunLike.congr_fun (h₁.unique hasFDerivAt_snd) v
  have h₁ : ContDiff ℝ 2 (deform W) := contDiff_id.add hu
  have h₂ : ContDiff ℝ 2 (deform X) := contDiff_id.add hx
  have hd : HasFDerivAt (deform W) (fderiv ℝ (deform X) p) p := by
    have he' : EqOn (deform W) (deform X) (closedRegion 2) :=
      fun q hq => congrArg (q + ·) (he hq)
    have hh := ((h₁.differentiable (by norm_num) p).hasFDerivAt)
    have heq := (arc_uniqueDiff _ hp).eq hh.hasFDerivWithinAt
      (((h₂.differentiable (by norm_num) p).hasFDerivAt).hasFDerivWithinAt.congr he' (he' hp))
    exact heq ▸ hh
  have hv : HasFDerivAt (orbitInput r W)
      ((fderiv ℝ (deform X) p).prod (velocityBlock r W p)) p :=
    hd.prodMk (((velocity_c1 h₁).differentiable one_ne_zero p).hasFDerivAt.const_smul
      (Real.sqrt (speedSq (r,0)))⁻¹)
  have hc := orbit_chain hb hu hw hg hp hf
  dsimp only at hc
  rw [← hc,hv.fderiv,← hA,eq_sub_iff_add_eq]
  apply ContinuousLinearMap.ext
  intro v
  change D (_,0) + D (0,_) = D (_, _)
  rw [← map_add]
  simp

end Dust.Spectral.Spatial
