import Ring.HFrame
import Ring.HExprZoom
import Ring.MatterExpr

noncomputable section
open Dust.Finite Dust.Clock Dust.RelMotion Matrix
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 900000

theorem matter_local {r ε δ t : ℝ} {χ : ShiftCut r} {W : XY → XY} {H : Metric}
    (hχ : ∀ x, 1 ≤ radial x → χ.val x = 0)
    (he : ε ∈ Set.Ioc (0:ℝ) (1/24)) (hw : BaselineChart W) (hu : AxialMetric H)
    (hg : ∀ d, ContDiff ℝ 4 (slotsOf H d))
    (hp : ∀ a, rad a ≤ 1 → MatterRegion δ (radiusAt ε W a) ε (areaAt W a)
      (sectionVelocity W a) (onRing ε W H a))
    (p : Space) (ha : rad (tubeLabel ε W p) ≤ 1) :
    MatterModel χ p H (spatialMatterRhs δ ε t W H) := by
  obtain ⟨R,J,w,V,F,hR,hJ,hw',hV,hF,hs⟩ := matter_frame_smooth he hw
  obtain ⟨hr,hj,_,hv,hg'⟩ := (hs hu p).1 ha
  have hm : MatterRegion δ (R p) ε (J p) (V p) ((F p)ᵀ * (H p * F p)) := by
    rw [hr,hj,hv,hg']
    exact hp _ ha
  let D := MatterDomain χ p H
  have hD : ∀ z x, D z x → radial x ≤ 2 := fun _ _ h => h.1
  have hq (q : MatterInput × Space → Space) (hd : ContDiff ℝ ∞ q)
      (h0 : ∀ x, q (0,x) = p)
      (hh : ∀ i j, HExpr D (fun z x => H (q (z,x)) i j) (H p i j)) (d : Slots) :
      HExpr D (fun z x => spatialMatterRhs δ ε t W H (q (z,x)) d.1 d.2)
        (spatialMatterRhs δ ε t W H p d.1 d.2) := by
    have eq (x : Space) := (hs hu x).2 δ t
    simp only [eq]
    exact h_frame (t:=t) (V:=fun z x => V (q (z,x))) (F:=fun z x => F (q (z,x)))
      (H:=fun z x => H (q (z,x))) hm
      (h_expr_zoom hD hR hd h0) (h_expr_zoom hD hJ hd h0) (h_expr_zoom hD hw' hd h0)
      (h_expr_zoom hD hV.fst hd h0) (h_expr_zoom hD hV.snd hd h0)
      (fun i j => h_expr_zoom hD (hF i j) hd h0) hh d.1 d.2
  apply matter_model_of_expr hχ
  · apply hq (fun y => p + y.1.1.1 • shiftPoint χ y.1.2.1 y.2)
    · have hc := χ.hd
      unfold shiftPoint
      fun_prop
    · intro x
      simp
    · exact h_shift_metric_expr χ p hg
  · apply hq (fun y => p + y.1.1.1 • y.2)
    · fun_prop
    · intro x
      simp
    · exact h_metric_expr χ p hg

end Dust.Spectral.Spatial
