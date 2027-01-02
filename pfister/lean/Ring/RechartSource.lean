import Ring.LowerArray
import Ring.SourceCorrection
noncomputable section
open Dust.Finite Dust.Clock MeasureTheory Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 430000
variable {s ε : ℝ} {Y : XY → XY}

variable {r t : ℝ} {hs : 3/2 < s-1} {ht : 3/2 < t-1}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {u : E → Motion hs} {W : E → XY → XY} {δ τ : E → ℝ}
  {a : SourceArray hs r}
set_option maxHeartbeats 1800000

theorem rechart_source {v : E → Motion fourthOrder} {φ : E → SourceArray hs 8}
    (ha : 5 ≤ s) (hu : LocalMotion hs 8 x u) (hv : LocalMotion fourthOrder 8 x v)
    (hb : ContDiffAt ℝ ∞ φ x) :
    ∃ c : E → SourceArray thirdOrder 8,
      Tendsto c (𝓝 x) (𝓝 (lowerArray hs (by linarith) (φ x))) ∧
      ∀ᶠ y in 𝓝 x, branchMetric thirdOrder 8 (lowerMotion fourthOrder thirdOrder (by norm_num) (v y))
        (c y) = branchMetric hs 8 (u y) (φ y) := by
  have h : 3 ≤ s := by linarith
  have hcoeff (i j : Index) : ContDiffAt ℝ ∞ (fun y => (φ y i j).val.1.val.2) x := by
    have hd := contDiffAt_pi.mp (contDiffAt_pi.mp hb i) j
    let P : weightedSource hs 8 →L[ℝ] Coeff :=
      (ContinuousLinearMap.snd ℝ spatialAmp Coeff).comp ((sourceSpace hs).subtypeL.comp
        ((ContinuousLinearMap.fst ℝ (sourceSpace hs) Shells).comp (weightedSource hs 8).subtypeL))
    exact P.contDiff.contDiffAt.comp x hd
  choose A hA he using fun i j => correction_coeff ha hu hv (hcoeff i j)
  let B := fun y i j => A i j y
  have ht : Tendsto B (𝓝 x) (𝓝 (0 : SourceArray thirdOrder 8)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => hA i j
  refine ⟨fun y => lowerArray hs h (φ y) + B y,?_,?_⟩
  · have hh := (((lowerArray hs h).continuous.tendsto (φ x)).comp
      hb.continuousAt.tendsto).add ht
    rw [add_zero] at hh
    exact hh
  have hA' := eventually_all.mpr fun i => eventually_all.mpr fun j => he i j
  have h0 : Tendsto v (𝓝 x) (𝓝 0) := hv.2.1 ▸ hv.1.continuousAt.tendsto
  filter_upwards [hA',h0.eventually (moved_regular (canonicalChart fourthOrder))] with y hy hm
  funext p i j
  let q := Function.invFun (movedPoint (canonicalChart fourthOrder) (v y)) p
  have heq : movedPoint (canonicalChart fourthOrder) (v y) q = p :=
    Function.rightInverse_invFun hm.1.2 p
  have hc := congrFun (hy i j) q
  rw [source_scalar,source_scalar,chartChange,heq] at hc
  have hM : movedPoint (canonicalChart thirdOrder)
      (lowerMotion fourthOrder thirdOrder (by norm_num) (v y)) =
      movedPoint (canonicalChart fourthOrder) (v y) := by
    funext w
    rw [movedPoint,movedPoint,lowerMotion_apply]
  simp only [branchMetric,movingDensity,hM,Pi.add_apply,map_add]
  change massWeight q * (amplitude thirdOrder 8 (lowerWeighted hs thirdOrder h 8 (φ y i j)) q +
    amplitude thirdOrder 8 (A i j y) q) = _
  rw [lowerWeighted_amp,mul_add]
  unfold sourceField at hc
  rw [hc,add_sub_cancel]

end Dust.Spectral.Spatial
