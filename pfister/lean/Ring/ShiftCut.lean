import Ring.ShiftRegularity
import Ring.FieldPatch
import Ring.LapTube
noncomputable section
open Filter Topology
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 650000

structure ShiftCut (r : ℝ) where
  val : Space → ℝ
  hd : ContDiff ℝ ∞ val
  one : val 0 = 1
  small : ∀ x, r ≤ ‖x‖ → val x = 0
  outer : ∀ x, 2 ≤ radial x → val x = 0

theorem shift_cut {r : ℝ} (hr : 0 < r) : Nonempty (ShiftCut r) := by
  let a := min r 1 / 2
  obtain ⟨χ,h,h'⟩ := ball_cut (show 0 < a by unfold a; positivity)
  have h₁ : 2*a ≤ r := by unfold a; linarith [min_le_left r 1]
  have h₂ : 2*a ≤ 1 := by unfold a; linarith [min_le_right r 1]
  exact ⟨χ.val,χ.smooth,h 0 (by simp [radial,radiusSq,Dust.xy]; unfold a; positivity),
    fun x hx => h' x (h₁.trans (hx.trans (space_norm_le_radial x))),
    fun x hx => h' x (by linarith)⟩

variable {r : ℝ}

def shiftDiff (χ : ShiftCut r) (p : Space) (ρ : ℝ) (g : Space → ℝ) (t x : Space) : ℝ :=
  g (p + ρ • x + χ.val x • t) - g (p + ρ • x)

theorem shift_diff_four (χ : ShiftCut r) (p : Space) (ρ : ℝ) {g : Space → ℝ}
    (hg : ContDiff ℝ 4 g) :
    ContDiff ℝ 4 (Function.uncurry (shiftDiff χ p ρ g)) := by
  have hχ : ContDiff ℝ 4 χ.val := χ.hd.of_le (by simp)
  unfold Function.uncurry shiftDiff
  fun_prop

theorem shift_diff_outer (χ : ShiftCut r) (p : Space) (ρ : ℝ) (g : Space → ℝ)
    (t x : Space) (hx : 4 ≤ radial x) : spaceLap (shiftDiff χ p ρ g t) x = 0 := by
  have hn : x ∉ tsupport (shiftDiff χ p ρ g t) := by
    apply notMem_tsupport_iff_eventuallyEq.mpr
    filter_upwards [radial_cont.continuousAt.eventually
      (lt_mem_nhds (show 2 < radial x by linarith))] with y hy
    simp [shiftDiff,χ.outer y hy.le]
  apply Finset.sum_eq_zero
  intro i _
  apply image_eq_zero_of_notMem_tsupport
  exact fun h => hn (tsupport_fderiv_apply_subset ℝ (spacePart (basis i.succ))
    (tsupport_fderiv_apply_subset ℝ (spacePart (basis i.succ)) h))

end Dust.Spectral.Spatial
