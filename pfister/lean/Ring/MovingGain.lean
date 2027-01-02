import Ring.DistributionEquation

noncomputable section
open MeasureTheory Set Dust.Finite
namespace Dust.Spectral

variable {M D : Op} {u : XY → XY} {w F G : XY → ℝ} {ε : ℝ}
  {s : Set XY} {k : NNReal} {v b : Pair} {r : ℝ} {n : ℕ}

theorem flux_unique {N : Op} (hm : FluxActs u M) (hn : FluxActs u N) : M = N := by
  apply ContinuousLinearMap.ext
  intro x
  exact Prod.ext (Lp.ext ((hm x).1.trans (hn x).1.symm))
    (Lp.ext ((hm x).2.trans (hn x).2.symm))

theorem drift_unique {N : Op} (hd : DriftActs u ε D) (hn : DriftActs u ε N) : D = N := by
  apply ContinuousLinearMap.ext
  intro x
  exact Prod.ext (Lp.ext ((hd x).1.trans (hn x).1.symm))
    ((hd x).2.trans (hn x).2.symm)

/-- A high-order realization agrees with the conservative expression on all Hʳ inputs. -/
def Compatible (hr : 0 ≤ r) (M D A : Op) : Prop :=
  ∀ x, realize (r-1) (A x) =
    (fluxD M (inclusion hr x),fluxD M (rotate (inclusion hr x))) -
      realize 0 (D (inclusion hr x))

theorem moving_gain (hr : 0 ≤ r) (hn : r ≤ 2*n)
    (h : LocalChart u k s) (he : 0 ≤ ε) (he' : ε ≤ 1/24)
    (hm : FluxActs u M) (hd : DriftActs u ε D)
    (hv : RealPair v (localized u F) (localized u G))
    (hb : Forcing u s w ε F G (realize (r-1) b))
    (hp : ∀ ψ, ContDiff ℝ 1 ψ → fluxEquation u s w ε F G ψ)
    (hw : ‖(qAction n 0).op‖ * cost k ε < 1)
    {A : Op} (ha : ‖(qAction n r).op‖ * ‖A‖ < 1) (hc : Compatible hr M D A) :
    Regular r (realize 0 v) := by
  obtain ⟨M',D',hm',hd',hl⟩ := weak_chart h he he'
  rw [flux_unique hm' hm,drift_unique hd' hd] at hl
  apply perturb_gain hr hn ha ((mul_le_mul_of_nonneg_left hl (norm_nonneg _)).trans_lt hw)
    _ (distribution_eq hm hd hv hb hp)
  intro x
  rw [weak_spec,hc x]


def LiftData (hr : 0 ≤ r) (n : ℕ) (u : XY → XY) (s : Set XY) (w : XY → ℝ)
    (ε : ℝ) (F G : XY → ℝ) (v : Pair) : Prop :=
  RealPair v (localized u F) (localized u G) ∧
  (∃ b : Pair, Forcing u s w ε F G (realize (r-1) b)) ∧
  ∃ M D A : Op, FluxActs u M ∧ DriftActs u ε D ∧
    ‖(qAction n r).op‖ * ‖A‖ < 1 ∧ Compatible hr M D A

theorem lift_data_gain (hr : 0 ≤ r) (hn : r ≤ 2*n)
    (h : LocalChart u k s) (he : 0 ≤ ε) (he' : ε ≤ 1/24)
    (hw : ‖(qAction n 0).op‖ * cost k ε < 1)
    (hp : ∀ ψ, ContDiff ℝ 1 ψ → fluxEquation u s w ε F G ψ)
    (ha : LiftData hr n u s w ε F G v) : Regular r (realize 0 v) := by
  obtain ⟨hv,⟨_,hb⟩,⟨_,_,_,hm,hd,hb',hc⟩⟩ := ha
  exact moving_gain hr hn h he he' hm hd hv hb hp hw hb' hc

theorem signed_ring_gain (hr : 0 ≤ r) (hn : r ≤ 2*n)
    (h : LocalChart u k s) (hs : MeasurableSet s)
    (hw : Measurable w) (hint : IntegrableOn w s)
    (he : 0 < ε) (he' : ε ≤ 1/24) (hc : ‖(qAction n 0).op‖ * cost k ε < 1) :
    let E := signedField u s w
    (LiftData hr n u s w ε (E (radialPart ε 1 0)) (E (radialPart ε 0 1)) v →
      Regular r (realize 0 v)) ∧
    (LiftData hr n u s w 0 (E (fun _ => flatX)) (E (fun _ => flatZ)) v →
      Regular r (realize 0 v)) := by
  have hz : cost k 0 ≤ cost k ε := by
    unfold cost
    gcongr
  exact ⟨lift_data_gain hr hn h he.le he' hc (fun _ hψ => (signed_flux h hs hw hint he he' hψ).1),
    lift_data_gain hr hn h le_rfl (by norm_num)
      ((mul_le_mul_of_nonneg_left hz (norm_nonneg _)).trans_lt hc)
      (fun _ hψ => (signed_flux h hs hw hint he he' hψ).2)⟩

end Dust.Spectral
#print axioms Dust.Spectral.moving_gain
#print axioms Dust.Spectral.signed_ring_gain
