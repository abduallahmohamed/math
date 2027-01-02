import Ring.VacuumCertificate
noncomputable section
open Filter Topology
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 900000

variable {r : ℝ}

abbrev MatterParam := ℝ × JetDataAt
abbrev MatterInput := MatterParam × Space × Changes

def matterDiff (χ : ShiftCut r) (p : Space) (ρ : ℝ) (M : Metric) (w x : Space) (d : Slots) :=
  ρ^2 * (zoom p ρ M (shiftPoint χ w x) d.1 d.2 - zoom p ρ M x d.1 d.2)

def MatterModel (χ : ShiftCut r) (p : Space) (H M : Metric) : Prop :=
  ∃ T : MatterInput → Changes,
    (∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ T z) ∧
    (∀ᶠ u in 𝓝 (0:Changes), T (0,0,u) = 0) ∧
    ∀ᶠ z in 𝓝 (0:MatterInput), ∀ κ : Space → ℝ, Continuous κ →
      (∀ x, radial x ≤ 2 → κ x = 1) →
      (∀ d, MatchesZoom κ p z.1.1 (slotsOf H d) (z.1.2 d)) →
      (∀ d, LocalRep 4 (z.2.2 d) (shiftDiff χ p z.1.1 (slotsOf H d) (z.1.1 • z.2.1))) →
      ∀ d, LocalRep 2 (T z d) (fun x => matterDiff χ p z.1.1 M z.2.1 x d)

theorem matter_difference (χ : ShiftCut r) {p : Space} {δ ρ : ℝ} {H M : Metric}
    (hg : ∀ i j, ContDiff ℝ 2 (fun q => H q i j))
    (he : ∀ x i j, spaceLap (fun z => zoom p ρ H z i j) x =
      zoomRhs δ (zoom p ρ H) (ρ^2 • zoom p ρ M) x i j)
    (hρ : 0 < ρ) :
    ∀ᶠ t in 𝓝 (0:Space), ∀ x i j,
      spaceLap (shiftDiff χ p ρ (fun q => H q i j) t) x =
        vacuumDiff χ δ (ρ⁻¹ • t) (zoom p ρ H) (shiftMetric χ p ρ H t) x i j +
        matterDiff χ p ρ M (ρ⁻¹ • t) x (i,j) := by
  filter_upwards [shift_window χ p hρ hg he (κ:=fun _ => 1) (fun _ _ => rfl)] with t hd
  intro x i j
  refine (hd x i j).trans ?_
  simp only [vacuumDiff,matterDiff,shiftRhs,zoomRhs,Pi.zero_apply,Matrix.zero_apply,
    Function.comp_apply,Pi.smul_apply,Matrix.smul_apply,smul_eq_mul]
  ring

end Dust.Spectral.Spatial
