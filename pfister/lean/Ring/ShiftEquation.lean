import Ring.ShiftCut
noncomputable section
open Filter Topology
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 800000
variable {r : ℝ} {B : ScalarOp} {I : Type} [Fintype I]

def ShiftEquation (χ : ShiftCut r) (B : ScalarOp) (g : I → Space → ℝ) (p : Space) : Prop :=
  ∃ (ρ : ℝ) (S : Space × (I → Coeff) → I → Coeff), 0 < ρ ∧
    ContDiffAt ℝ ∞ (shiftMap B S) (0,0) ∧
    ‖fderiv ℝ (fun x => shiftMap B S (0,x)) 0‖ < 1 ∧
    ∀ᶠ y in 𝓝 ((0:Space),(0:I → Coeff)),
      (∀ i, LocalRep 4 (y.2 i) (shiftDiff χ p ρ (g i) y.1)) →
      ∀ i, LocalRep 2 (S y i) (spaceLap (shiftDiff χ p ρ (g i) y.1))

private theorem take_slice {f : Space → Space → ℝ}
    (h : ContDiff ℝ 2 (Function.uncurry f)) (t : Space) : ContDiff ℝ 2 (f t) := by
  have ht : ContDiff ℝ 2 (fun x : Space => (t,x)) := contDiff_const.prodMk contDiff_id
  exact h.comp (f:=fun x => (t,x)) ht

theorem shift_equation_regular {χ : ShiftCut r} {g : I → Space → ℝ} {p : Space}
    (hB : LapRecovery r B) (hg : ∀ i, ContDiff ℝ 4 (g i))
    (he : ShiftEquation χ B g p) : ∀ i, ContDiffAt ℝ ∞ (g i) p := by
  obtain ⟨ρ,S,_,hs,hd,hl⟩ := he
  let f := fun t i => shiftDiff χ p ρ (g i) t
  have hj (i : I) : ContDiff ℝ 2 (Function.uncurry (fun t => spaceLap (f t i))) :=
    contDiff_iff_contDiffAt.mpr fun _ =>
      joint_lap_four (f:=shiftDiff χ p ρ (g i)) (shift_diff_four χ p ρ (hg i)).contDiffAt
  apply shift_regularity (f:=f) hB _ _ _ hs hd hl
  · filter_upwards with t
    intro i
    refine ⟨take_slice (f:=shiftDiff χ p ρ (g i))
      ((shift_diff_four χ p ρ (hg i)).of_le (by norm_num)) t,?_,
      take_slice (f:=fun t => spaceLap (f t i)) (hj i) t,shift_diff_outer χ p ρ (g i) t⟩
    intro x hx
    simp [f,shiftDiff,χ.small x hx]
  · intro η hη
    apply eventually_all.mpr
    intro i
    have hz : spaceLap (f 0 i) = 0 := by
      have hz' : f 0 i = 0 := by funext x; simp [f,shiftDiff]
      have h0 (j : Index) : partialD j 0 = 0 := by funext q; simp [partialD]
      funext x
      simp [hz',spaceLap,h0]
    filter_upwards [lap_tube (f:=fun t => spaceLap (f t i))
      (fun _ => (hj i).contDiffAt) hz η hη] with t ht
    exact fun x hx => (ht x hx).2
  · filter_upwards with t
    intro i
    simp [f,shiftDiff,χ.one]

end Dust.Spectral.Spatial
