import Ring.VacuumDifference
import Ring.FrozenSlice
import Ring.ZoomJet
import Ring.ShiftEquation
noncomputable section
open Filter Topology
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 750000
variable {r : ℝ}

abbrev Slots := Index × Index
abbrev JetDataAt := Slots → ZoomJet
abbrev Changes := Slots → Coeff
abbrev ZoomData := FrozenData × JetDataAt
abbrev VacuumOp := ZoomData → Space × Changes → Changes

def slotsOf (H : Metric) (d : Slots) (x : Space) := H x d.1 d.2

def ModelsVacuum (χ : ShiftCut r) (κ : Space → ℝ) (S : VacuumOp) : Prop :=
  ∀ᶠ a in 𝓝 (0:ZoomData),
    ContDiffAt ℝ ∞ (S a) (0,0) ∧
    ∀ᶠ y in 𝓝 ((0:Space),(0:Changes)),
      ∀ (δ : ℝ) (H : Metric) (p : Space) (ρ : ℝ),
        a.1 = frozenData δ H p →
        (∀ d, MatchesZoom κ p ρ (slotsOf H d) (a.2 d)) →
        (∀ d, ContDiff ℝ 4 (slotsOf H d)) →
        (∀ d, LocalRep 4 (y.2 d) (shiftDiff χ p ρ (slotsOf H d) (ρ • y.1))) →
        ∀ d : Slots, LocalRep 2 (S a y d)
          (fun x => vacuumDiff χ δ y.1 (zoom p ρ H)
            (shiftMetric χ p ρ H (ρ • y.1)) x d.1 d.2)

def VacuumModel (χ : ShiftCut r) : Prop :=
  ∃ (κ : Space → ℝ) (S : VacuumOp),
    ContDiff ℝ 2 κ ∧ (∀ x, radial x ≤ 2 → κ x = 1) ∧ (∀ x, 4 ≤ radial x → κ x = 0) ∧
    ModelsVacuum χ κ S ∧
    ContDiffAt ℝ 1 (fun z : ZoomData × Changes => S z.1 (0,z.2)) (0,0) ∧
    ∀ᶠ u in 𝓝 (0:Changes), S 0 (0,u) = 0

theorem zoom_data {κ : Space → ℝ} (hc : ContDiff ℝ 2 κ)
    (ho : ∀ x, 4 ≤ radial x → κ x = 0)
    (p : Space) {H : Metric} (hg : ∀ d, ContDiff ℝ 4 (slotsOf H d)) :
    ∃ A : ℝ → JetDataAt, Tendsto A (𝓝 0) (𝓝 0) ∧
      ∀ᶠ ρ in 𝓝 0, ∀ d, MatchesZoom κ p ρ (slotsOf H d) (A ρ d) := by
  choose a ta ha using fun d => zoom_jet hc ho p (hg d)
  exact ⟨fun t d => a d t,tendsto_pi_nhds.mpr ta,eventually_all.mpr ha⟩

theorem shift_map_smooth (L : ScalarOp) {S : Space × Changes → Changes}
    (hs : ContDiffAt ℝ ∞ S (0,0)) :
    ContDiffAt ℝ ∞ (shiftMap L S) (0,0) :=
  contDiffAt_pi.mpr fun d => L.contDiff.contDiffAt.comp _ (contDiffAt_pi.mp hs d)

end Dust.Spectral.Spatial
