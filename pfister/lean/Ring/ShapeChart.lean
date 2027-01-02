import Ring.ChartDerivative
import Ring.DriftCoordinate

noncomputable section
open Dust.Finite MeasureTheory Filter Topology
namespace Dust.Spectral
variable {r : ℝ} {u : XY → XY} {k : NNReal}
set_option maxHeartbeats 1200000

lemma lower_embed {t : ℝ} (ht : 1 < t) (hr : 1 < r) (hle : t ≤ r)
    (x : Pair) (p : Plane) :
    sobolevEmbed ht (inclusion hle x).1 p = sobolevEmbed hr x.1 p := by
  obtain ⟨v,hv,he⟩ := sobolevEmbed_represents hr x.1
  have h : represent t (inclusion hle x).1 = (v : Field) :=
    (congrArg Prod.fst (inclusion_spec hle x)).trans hv
  exact congrFun (Measure.eq_of_ae_eq ((sobolevEmbed_ae ht _ _ h).symm.trans he)
    (sobolevEmbed ht _).continuous (sobolevEmbed hr _).continuous) p

theorem chart_inputs {hr : 1 < r-1} {x : Pair} (h : SmallChange u k)
    (hx : ShapeRep hr u x) : ChartInputs hr u x := by
  have h0 (p : Plane) := shape_derivative h hx 0 p
  have h1 (p : Plane) := shape_derivative h hx 1 p
  simp only [xy_axes.1] at h0
  simp only [xy_axes.2] at h1
  exact ⟨fun p => (lower_embed hr (by linarith : 1 < r) (by linarith) x p).trans (hx p).1,
    fun p => (h0 p).1, fun p => (h1 p).1, fun p => (h0 p).2, fun p => (h1 p).2⟩

def makeChart {hr : 1 < r-1} {q : Shape} (h : SmallChange u k)
    (hx : ShapeRep hr u q.2) (hz : ‖radiusOp hr q‖ < 1) : StrongChart hr u q.1 :=
  let H := chart_inputs h hx
  fromGradients hr q.2.1 q.2.2 (driftCoord hr q) H.fx H.fy H.gx H.gy (drift_value h H hz)

theorem shape_small (hr : 1 < r-1) (n : ℕ) :
    ∀ᶠ q : Shape in 𝓝 0, ∀ {u : XY → XY} {k : NNReal} (_h : SmallChange u k)
      (_hx : ShapeRep hr u q.2), ∃ C : StrongChart hr u q.1, ‖(qAction n r).op‖ * C.budget < 1 := by
  obtain ⟨δ,hδ,hb⟩ := StrongChart.small_budget hr n
  have hz : ‖radiusOp hr 0‖ < 1 := by simp [radiusOp,radiusTerm]
  have he := (radius_smooth hr).continuous.continuousAt.norm.eventually (gt_mem_nhds hz)
  have hd : ‖driftCoord hr 0‖ < δ := by
    rw [show (0 : Shape) = (0,0) from rfl,drift_zero,norm_zero]; exact hδ
  have hd' := (drift_smooth_at hr 0 hz).continuousAt.norm.eventually (gt_mem_nhds hd)
  have small (T : Shape →L[ℝ] Coeff) : ∀ᶠ q in 𝓝 0, ‖T q‖ < δ :=
    T.continuous.continuousAt.norm.eventually (gt_mem_nhds (by simpa using hδ : ‖T 0‖ < δ))
  let snd := ContinuousLinearMap.snd ℝ ℝ Pair
  filter_upwards [he,hd',small ((partialOp r 1).comp (second.comp snd)),
    small ((partialOp r 1).comp (first.comp snd)),small ((partialOp r 0).comp (second.comp snd)),
    small ((partialOp r 0).comp (first.comp snd))] with q hq hδ' ha hb' hc hd''
  intro u k h hx
  refine ⟨makeChart h hx hq,hb _ ?_ hb' ?_ ?_ hδ'⟩
  · change ‖partialOp r 1 (-q.2.2)‖ < δ
    rw [map_neg,norm_neg]; exact ha
  · change ‖-partialOp r 0 (-q.2.2)‖ < δ
    rw [map_neg,neg_neg]; exact hc
  · change ‖-partialOp r 0 q.2.1‖ < δ
    rw [norm_neg]; exact hd''

end Dust.Spectral
