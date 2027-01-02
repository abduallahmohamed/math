import Ring.VacuumWindow
noncomputable section
open Filter Topology
namespace Dust.Spectral.Spatial
variable {r : ℝ}
set_option maxHeartbeats 750000

def vacuumDiff (χ : ShiftCut r) (δ : ℝ) (w : Space) (G V : Metric)
    (x : Space) (i j : Index) :=
  shiftRhs χ w δ (G + V) 0 x i j - zoomRhs δ G 0 x i j

theorem vacuum_difference (χ : ShiftCut r) {p : Space} {δ : ℝ} {H M : Metric}
    (hg : ∀ i j, ContDiff ℝ 2 (fun q => H q i j))
    (he : ∀ (ρ : ℝ) x i j, spaceLap (fun z => zoom p ρ H z i j) x =
      zoomRhs δ (zoom p ρ H) (ρ^2 • zoom p ρ M) x i j)
    (hm : ∀ᶠ z in 𝓝 p, M z = 0) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ᶠ t in 𝓝 (0:Space), ∀ x i j,
      spaceLap (shiftDiff χ p ρ (fun q => H q i j) t) x =
        vacuumDiff χ δ (ρ⁻¹ • t) (zoom p ρ H) (shiftMetric χ p ρ H t) x i j := by
  filter_upwards [(vacuum_window χ hm).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with ρ hw hρ
  have ht : Tendsto (fun t : Space => ρ⁻¹ • t) (𝓝 0) (𝓝 0) := by
    have h : Continuous (fun t : Space => ρ⁻¹ • t) := by fun_prop
    simpa using h.tendsto 0
  filter_upwards [ht.eventually hw,
    shift_window χ p hρ hg (he ρ) (κ:=fun _ => 1) (fun _ _ => rfl)] with t ht' hd
  intro x i j
  refine (hd x i j).trans ?_
  rw [ht',one_mul]
  simp only [vacuumDiff,shiftRhs,zoomRhs,Pi.zero_apply,Matrix.zero_apply]
  ring

end Dust.Spectral.Spatial
