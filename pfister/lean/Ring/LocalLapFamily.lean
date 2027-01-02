import Ring.CompactCorrection
import Ring.LocalLapInverse

noncomputable section
open MeasureTheory Filter Topology
namespace Dust.Spectral.Spatial
variable {E : Type} [TopologicalSpace E] {x : E} {f : E → Space → ℝ}

def LapRecovery (r : ℝ) (B : ScalarOp) : Prop :=
  ∀ (g : Space → ℝ), ContDiff ℝ 2 g → (∀ p, r ≤ ‖p‖ → g p = 0) →
    ∀ y, LocalRep 2 y (spaceLap g) → LocalRep 4 (B y) g

theorem small_lap_family {r : ℝ} {B : ScalarOp} (hB : LapRecovery r B)
    (hc : ∀ᶠ y in 𝓝 x, ContDiff ℝ 2 (f y) ∧ (∀ p, r ≤ ‖p‖ → f y p = 0) ∧
      ContDiff ℝ 2 (spaceLap (f y)) ∧ ∀ p, 4 ≤ radial p → spaceLap (f y) p = 0)
    (hu : ∀ η : ℝ, 0 < η → ∀ᶠ y in 𝓝 x, ∀ p, radial p ≤ 8 →
      |spaceLap (f y) p| ≤ η ∧ |spaceLap (spaceLap (f y)) p| ≤ η) :
    ∃ z : E → Coeff, Tendsto z (𝓝 x) (𝓝 0) ∧ ∀ᶠ y in 𝓝 x, LocalRep 4 (z y) (f y) := by
  obtain ⟨A,hA,he⟩ := compact_correction (f:=fun y => spaceLap (f y)) (hc.mono fun _ h=>h.2.2) hu
  let z := fun y => (A y).val.1.val.2
  have hz : Tendsto z (𝓝 x) (𝓝 0) :=
    by
      have H := tendsto_subtype_rng.mp hA
      have J := tendsto_subtype_rng.mp H.fst_nhds
      exact J.snd_nhds
  refine ⟨B ∘ z,by simpa only [map_zero] using (B.continuous.tendsto 0).comp hz,?_⟩
  filter_upwards [he,hc] with y hy h
  apply hB _ h.1 h.2.1
  rw [← hy]
  have hs : (3:ℝ)/2 < 3-1 := by norm_num
  have hv : LocalRep (3-1) (z y) (sourceField (amplitude _ _ (A y))) :=
    rep_embed hs (source_rep hs (A y).val.1)
  norm_num at hv
  exact hv

end Dust.Spectral.Spatial
