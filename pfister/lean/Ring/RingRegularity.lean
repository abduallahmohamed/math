import Ring.LocalRep
import Ring.MovingGain

noncomputable section
open MeasureTheory Real Set Dust.Finite
namespace Dust.Spectral

variable {u : XY → XY} {s : Set XY} {k : NNReal} {ε W r : ℝ} {w : XY → ℝ}
    {n : ℕ} {F G : XY → ℝ}

def StrongData (hr : 0 ≤ r) (n : ℕ) (u : XY → XY) (s : Set XY) (w : XY → ℝ)
    (ε : ℝ) (F G : XY → ℝ) : Prop :=
  (∃ b : Pair, Forcing u s w ε F G (realize (r-1) b)) ∧
  ∃ M D A : Op, FluxActs u M ∧ DriftActs u ε D ∧
    ‖(qAction n r).op‖ * ‖A‖ < 1 ∧ Compatible hr M D A

def HasLift (hr : 0 ≤ r) (n : ℕ) (u : XY → XY) (s : Set XY) (w : XY → ℝ)
    (ε : ℝ) (F G : XY → ℝ) : Prop :=
  ∃ v : Pair, RealPair v (localized u F) (localized u G) ∧
    (StrongData hr n u s w ε F G → Regular r (realize 0 v))

theorem localized_lifts (hr : 0 ≤ r) (hn : r ≤ 2*n) (h : LocalChart u k s)
    (hs : MeasurableSet s) (hw : Measurable w) (hint : IntegrableOn w s)
    (hW : 0 ≤ W) (hb : ∀ q ∈ s, ‖w q‖ ≤ W)
    (he : 0 < ε) (he' : ε ≤ 1/24) (hc : ‖(qAction n 0).op‖ * cost k ε < 1) :
    let E := signedField u s w
    HasLift hr n u s w ε (E (radialPart ε 1 0)) (E (radialPart ε 0 1)) ∧
    HasLift hr n u s w 0 (E (fun _ => flatX)) (E (fun _ => flatZ)) := by
  obtain ⟨v,z⟩ := h.signed_equations hs hw hint he he'
  obtain ⟨x,hx⟩ := local_rep h hs hw hW hb
    (h.ring_sample he he' (by norm_num : (1:ℝ)^2+0^2 ≤ 1)) v.1
  obtain ⟨y,hy⟩ := local_rep h hs hw hW hb
    (h.ring_sample he he' (by norm_num : (0:ℝ)^2+1^2 ≤ 1)) v.2.1
  obtain ⟨a,ha⟩ := local_rep h hs hw hW hb h.log_sample.1 z.1
  obtain ⟨b,hb'⟩ := local_rep h hs hw hW hb h.log_sample.2 z.2.1
  exact ⟨⟨(x,y),⟨hx,hy⟩,fun hdata =>
    (signed_ring_gain hr hn h hs hw hint he he' hc).1 ⟨⟨hx,hy⟩,hdata⟩⟩,
    ⟨(a,b),⟨ha,hb'⟩,fun hdata =>
    (signed_ring_gain hr hn h hs hw hint he he' hc).2 ⟨⟨ha,hb'⟩,hdata⟩⟩⟩

end Dust.Spectral
#print axioms Dust.Spectral.localized_lifts
