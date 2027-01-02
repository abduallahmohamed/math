import Ring.ShiftDifference
noncomputable section
open Filter Topology
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 700000
variable {r : ℝ}

def shiftMetric (χ : ShiftCut r) (p : Space) (ρ : ℝ) (H : Metric) (t : Space) : Metric :=
  fun x i j => shiftDiff χ p ρ (fun q => H q i j) t x

theorem shift_metric_eq (χ : ShiftCut r) (p : Space) {ρ : ℝ} (hρ : 0 < ρ)
    (H : Metric) (t : Space) :
    zoom p ρ H + shiftMetric χ p ρ H t = zoom p ρ H ∘ shiftPoint χ (ρ⁻¹ • t) := by
  funext z
  apply Matrix.ext
  intro i j
  change H (p + ρ • z) i j + (H (p + ρ • z + χ.val z • t) i j - H (p + ρ • z) i j) =
    H (p + ρ • (z + χ.val z • (ρ⁻¹ • t))) i j
  rw [add_sub_cancel,smul_add,← add_assoc,smul_comm ρ (χ.val z),smul_inv_smul₀ hρ.ne']

theorem shift_window (χ : ShiftCut r) (p : Space) {ρ : ℝ} (hρ : 0 < ρ)
    {δ : ℝ} {H M : Metric}
    (hg : ∀ i j, ContDiff ℝ 2 (fun q => H q i j))
    (he : ∀ x i j, spaceLap (fun z => zoom p ρ H z i j) x =
      zoomRhs δ (zoom p ρ H) M x i j)
    {κ : Space → ℝ} (hk : ∀ x, radial x ≤ 2 → κ x = 1) :
    ∀ᶠ t in 𝓝 (0 : Space), ∀ x i j,
      let V := shiftMetric χ p ρ H t
      spaceLap (fun z => V z i j) x =
        κ x * (shiftRhs χ (ρ⁻¹ • t) δ (zoom p ρ H + V)
          (M ∘ shiftPoint χ (ρ⁻¹ • t)) x i j - zoomRhs δ (zoom p ρ H) M x i j) := by
  filter_upwards [shift_difference χ p hρ hg he] with t ht
  intro x i j V
  rw [show zoom p ρ H + V = _ from shift_metric_eq χ p hρ H t,← ht x i j]
  by_cases hx : radial x ≤ 2
  · rw [hk x hx,one_mul]; rfl
  have hn : x ∉ tsupport (shiftDiff χ p ρ (fun q => H q i j) t) := by
    apply notMem_tsupport_iff_eventuallyEq.mpr
    filter_upwards [radial_cont.continuousAt.eventually (lt_mem_nhds (lt_of_not_ge hx))]
      with y hy
    simp [shiftDiff,χ.outer y hy.le]
  have hz : spaceLap (shiftDiff χ p ρ (fun q => H q i j) t) x = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    apply image_eq_zero_of_notMem_tsupport
    exact fun h => hn (tsupport_fderiv_apply_subset ℝ (spacePart (basis a.succ))
      (tsupport_fderiv_apply_subset ℝ (spacePart (basis a.succ)) h))
  rw [hz,mul_zero]
  exact hz

end Dust.Spectral.Spatial
