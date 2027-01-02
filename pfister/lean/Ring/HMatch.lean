import Ring.HOperator
import Ring.InnerCut
noncomputable section
open Filter Topology
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 900000

variable {r : ℝ} (χ : ShiftCut r)

def HMatch (a : ZoomData) (y : Space × Changes) : Prop :=
  ∀ (κ : Space → ℝ) (x : Space) (δ : ℝ) (H V : Metric) (p : Space) (ρ : ℝ),
    Continuous κ → κ x = 1 → a.1 = frozenData δ H p →
    (∀ d, MatchesZoom κ p ρ (slotsOf H d) (a.2 d)) →
    (∀ d, ContDiff ℝ 4 (slotsOf H d)) →
    (∀ d, LocalRep 4 (y.2 d) (slotsOf V d)) →
    (∀ d, ContDiff ℝ 2 (slotsOf V d)) →
    ∀ i j, hRead x (hRhs χ a y.1 y.2 i j) =
      (shiftRhs χ y.1 δ (zoom p ρ H + V) 0 x i j : ℂ)

theorem shift_rhs_origin (δ : ℝ) (G : Metric) (x : Space) (i j : Index) :
    shiftRhs χ 0 δ G 0 x i j = zoomRhs δ G 0 x i j := by
  have hp (d : Index) (f : Space → ℝ) : shiftPartial χ 0 d f = partialD d f := by
    funext q
    simp [shiftPartial,shiftDir,partialD]
  let I := (trialMetric δ G x)⁻¹
  have hq : quadRic (shiftJetField χ 0 G x) I i j 0 = quadRic G I i j x := by
    have h (d a b : Index) :
        partialD d (fun z => shiftJetField χ 0 G x z a b) 0 =
          1 * partialD d (fun z => G z a b) x := by
      rw [shift_jet_eq,hp,one_mul]
    simpa using quad_transport h I i j
  unfold I at hq
  simp only [shiftRhs,zoomRhs,shiftTrace,hp,metricTraceD2,hq]

theorem h_match_origin {a : ZoomData} (hr : HMatch χ a 0)
    {κ : Space → ℝ} {x : Space} {δ : ℝ} {H : Metric} {p : Space} {ρ : ℝ}
    (hc : Continuous κ) (hx : κ x = 1) (ha : a.1 = frozenData δ H p)
    (hm : ∀ d, MatchesZoom κ p ρ (slotsOf H d) (a.2 d))
    (hg : ∀ d, ContDiff ℝ 4 (slotsOf H d)) (i j : Index) :
    hRead x (hRhs χ a 0 0 i j) = (zoomRhs δ (zoom p ρ H) 0 x i j : ℂ) := by
  have hu (d : Slots) : LocalRep 4 0 (slotsOf 0 d) := by
    apply rep_embed (by norm_num)
    intro z
    simp [slotsOf]
  have hv (d : Slots) : ContDiff ℝ 2 (slotsOf 0 d) := contDiff_const
  have he := hr κ x δ H 0 p ρ hc hx ha hm hg hu hv i j
  simpa only [Prod.fst_zero,Prod.snd_zero,add_zero,shift_rhs_origin] using he

end Dust.Spectral.Spatial
