import Ring.ShapeChart

noncomputable section
open Dust.Finite MeasureTheory Real
open scoped ContDiff
namespace Dust.Spectral
variable {r : ℝ} {u : XY → XY} {k : NNReal} {s : Set XY} {w : XY → ℝ}
set_option maxHeartbeats 1200000

def Represents {t : ℝ} (ht : 1 < t) (a : Coeff) (f : XY → ℝ) :=
  ∀ p, sobolevEmbed ht a p = (f (xy p) : ℂ)

lemma Represents.test {t : ℝ} {ht : 1 < t} {a : Coeff} {f : XY → ℝ}
    (ha : Represents ht a f) (l : ℂ →L[ℝ] ℝ) (φ : Probe) :
    l (represent t a φ) = ∫ p, f p * probe l φ p := by
  obtain ⟨b,hb,he⟩ := sobolevEmbed_represents ht a
  rw [hb,← zero_rep]
  apply probe_eval
  filter_upwards [he] with p hp
  exact hp.trans (ha p)

def densityCoord (hr : 1 < r-1) (q : Shape) (a : Coeff) := divide (radiusOp hr q) a

theorem density_smooth {hr : 1 < r-1} {q : Shape} (hz : ‖radiusOp hr q‖ < 1) (a : Coeff) :
    ContDiffAt ℝ ∞ (fun z : Shape × Coeff => densityCoord hr z.1 z.2) (q,a) :=
  (divide_smooth_at hz a).comp (f := fun z : Shape × Coeff => (radiusOp hr z.1,z.2)) (q,a)
    (((radius_smooth hr).comp contDiff_fst).prodMk contDiff_snd).contDiffAt

theorem density_test {hr : 1 < r-1} {q : Shape} {a : Coeff} (h : LocalChart u k s)
    (hs : MeasurableSet s) (hx : ShapeRep hr u q.2) (hz : ‖radiusOp hr q‖ < 1)
    (ha : Represents hr a (s.indicator w)) (l : ℂ →L[ℝ] ℝ) (φ : Probe) :
    l (represent (r-1) (densityCoord hr q a) φ) =
      ∫ p in s, w p * (probe l φ p / radialWeight q.1 (deform u p)) := by
  have hv : Represents hr (densityCoord hr q a)
      (s.indicator (fun p => w p / radialWeight q.1 (deform u p))) := by
    intro p
    rw [densityCoord,radiusOp,divide_value hr _ _ hz,ha p]
    by_cases hp : xy p ∈ s
    · have ht : taper (xy p) = 1 := Real.smoothTransition.one_of_one_le (by
        have := h.inside _ hp
        linarith)
      simp only [Set.indicator_of_mem hp,radiusTerm,map_smul,smul_apply,Complex.real_smul,
        map_add,add_apply,(radius_exists hr).choose_spec,(chart_inputs h.toSmallChange hx).f]
      rw [mask_one (by rw [ht]; norm_num : taper (xy p) ≠ 0)]
      simp [radialWeight,deform]
    · simp [hp]
  rw [hv.test,← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards with p
  by_cases hp : p ∈ s
  · simp only [Set.indicator_of_mem hp]; ring
  · simp [hp]

end Dust.Spectral
