import Ring.BandCoordinate

noncomputable section
open Dust.Finite MeasureTheory Filter Topology Real
namespace Dust.Spectral
variable {r : ℝ} {u : XY → XY} {k : NNReal} {F G w : XY → ℝ} {s : Set XY}
set_option maxHeartbeats 1400000

def forceCoord (hr : 1 < r-1) (q : Shape) (a : Coeff) (v : Pair) : Pair :=
  ((2*π) • densityCoord hr q a + bandCoord hr q.2 v,bandCoord hr q.2 (rotate v))

theorem forcing_spec {hr : 1 < r-1} {q : Shape} {a : Coeff} {v : Pair}
    (h : LocalChart u k s) (hs : MeasurableSet s) (hx : ShapeRep hr u q.2)
    (hz : ‖radiusOp hr q‖ < 1) (ha : Represents hr a (s.indicator w))
    (hf : BandRep hr u F v.1) (hg : BandRep hr u G v.2) :
    Forcing u s w q.1 F G (realize (r-1) (forceCoord hr q a v)) := by
  have H := chart_inputs h.toSmallChange hx
  intro l φ
  constructor
  · change l (represent (r-1) ((2*π) • densityCoord hr q a + bandCoord hr q.2 v) φ) = _
    rw [map_add,map_smul,add_apply,smul_apply,map_add,map_smul,smul_eq_mul,
      density_test h hs hx hz ha,(band_rep H hf hg).test,band_value h.toSmallChange]
  · change l (represent (r-1) (bandCoord hr q.2 (rotate v)) φ) = _
    rw [(band_rep (v := rotate v) H hg hf.neg).test,band_value h.toSmallChange]

def RegularPair (r : ℝ) (u : XY → XY) (F G : XY → ℝ) :=
  ∃ v : Pair, RealPair v (localized u F) (localized u G) ∧ Regular r (realize 0 v)

def ActiveBand {t : ℝ} (ht : 1 < t) (u : XY → XY) (F G : XY → ℝ) :=
  ∃ v : Pair, BandRep ht u F v.1 ∧ BandRep ht u G v.2

theorem regular_near (hr : 1 < r-1) (n : ℕ) :
    ∀ᶠ q : Shape in 𝓝 0, ∀ {u : XY → XY} {k : NNReal} {s : Set XY} {w F G : XY → ℝ},
      LocalChart u k s → MeasurableSet s → ShapeRep hr u q.2 → 0 ≤ q.1 → q.1 ≤ 1/24 →
      HasLift (show 0 ≤ r by linarith) n u s w q.1 F G →
      (∃ a, Represents hr a (s.indicator w)) → ActiveBand hr u F G → RegularPair r u F G := by
  have hz : ‖radiusOp hr 0‖ < 1 := by simp [radiusOp,radiusTerm]
  filter_upwards [shape_small hr n,
    (radius_smooth hr).continuous.continuousAt.norm.eventually (gt_mem_nhds hz)] with q hc hq
  rintro u k s w F G h hs hx he he' hl ⟨a,ha⟩ ⟨v,hf,hg⟩
  obtain ⟨C,hC⟩ := hc h.toSmallChange hx
  exact C.regular h he he' hl ⟨_,forcing_spec h hs hx hq ha hf hg⟩ hC

end Dust.Spectral
