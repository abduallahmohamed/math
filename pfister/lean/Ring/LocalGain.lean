import Ring.LocalDerivative
import Ring.SpatialRecover
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 1400000

open Filter Topology
variable {s t : ℝ} {x y : Coeff} {f g : Space → ℝ}

theorem rep_unique (hx : LocalRep s x f) (hy : LocalRep t y f) :
    represent s x = represent t y := by
  obtain ⟨a,he,ha⟩ := hx
  obtain ⟨b,hb,hg⟩ := hy
  rw [he,hb,show a = b from Lp.ext (ha.trans hg.symm)]

theorem rec_lap_exists (s : ℝ) (n : ℕ) :
    ∃ T : ScalarOp, ∀ x, represent s (T x) = reconstruct n (represent (s-2) x) := by
  apply graph_lift (represent s) (represent_injective _)
    (((reconstruct n).restrictScalars ℝ).comp (represent (s-2)))
  intro x
  obtain ⟨z,hz⟩ := reconstruct_gain n (rep_regular (s-2) x)
  exact ⟨z,(represented s z _).mpr hz⟩

variable {n : ℕ}

def lapLift (s : ℝ) (hn : s ≤ 2*n) : Coeff × Coeff →L[ℝ] Coeff :=
  (smooth_exists hn).choose.comp (.fst ℝ _ _) +
    (rec_lap_exists s n).choose.comp (.snd ℝ _ _)

theorem lapLift_spec (hn : s ≤ 2*n) (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (hx : LocalRep 0 x f) (hy : LocalRep (s-2) y (spaceLap f)) :
    LocalRep s (lapLift s hn (x,y)) f := by
  obtain ⟨a,ha,he⟩ := rep_lap hx hf hc
  have eq := (rep_unique hy ha).trans he
  obtain ⟨b,hb,hg⟩ := hx
  refine ⟨b,?_,hg⟩
  change represent s ((smooth_exists hn).choose x + (rec_lap_exists s n).choose y) = _
  rw [map_add,(smooth_exists hn).choose_spec,(rec_lap_exists s n).choose_spec,eq,
    reconstruct_identity,hb]

end Dust.Spectral.Spatial
