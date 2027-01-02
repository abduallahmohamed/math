import Ring.MatterDifference
import Ring.HExpr

noncomputable section
open Filter Topology
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 900000

variable {r : ℝ} (χ : ShiftCut r) (p : Space)

def MatterDomain (H : Metric) (z : MatterInput) (x : Space) : Prop :=
  radial x ≤ 2 ∧ ∃ κ : Space → ℝ, Continuous κ ∧ κ x = 1 ∧
    (∀ d, MatchesZoom κ p z.1.1 (slotsOf H d) (z.1.2 d)) ∧
    (∀ d, LocalRep 4 (z.2.2 d) (shiftDiff χ p z.1.1 (slotsOf H d) (z.1.1 • z.2.1)))

variable {H : Metric} (hh : ∀ d, ContDiff ℝ 4 (slotsOf H d))
include hh

theorem h_metric_expr (i j : Index) :
    HExpr (MatterDomain χ p H) (fun z x => zoom p z.1.1 H x i j) (H p i j) := by
  refine ⟨fun z => hConst (H p i j) + hPure (z.1.2 (i,j)).1,by simp,
    Eventually.of_forall (fun z => by fun_prop),Eventually.of_forall ?_⟩
  rintro z x ⟨_,κ,hk,hx,hm,_⟩
  have hc : Continuous (fun x : Space => slotsOf H (i,j) (p + z.1.1 • x)) :=
    (hh (i,j)).continuous.comp (f := fun x : Space => p + z.1.1 • x) (by fun_prop)
  rw [map_add,hRead_const,h_read_rep (hm (i,j)).1 (hk.mul (hc.sub continuous_const)) x,
    hx,one_mul,Complex.ofReal_sub]
  simp [zoom,slotsOf]

theorem h_shift_metric_expr (i j : Index) :
    HExpr (MatterDomain χ p H)
      (fun z x => zoom p z.1.1 H (shiftPoint χ z.2.1 x) i j) (H p i j) := by
  obtain ⟨F,h0,hd,he⟩ := h_metric_expr χ p hh i j
  refine ⟨fun z => F z + hPure (changeJet (z.2.2 (i,j))).1,by simp [h0],?_,?_⟩
  · filter_upwards [hd] with z hz
    exact hz.add (by fun_prop)
  filter_upwards [he] with z hz
  intro x hx
  rw [map_add,hz x hx]
  obtain ⟨_,κ,_,_,_,hu⟩ := hx
  have hc : ContDiff ℝ 2 (shiftDiff χ p z.1.1 (slotsOf H (i,j)) (z.1.1 • z.2.1)) :=
    ((shift_diff_four χ p z.1.1 (hh (i,j))).comp
      (f := fun x : Space => (z.1.1 • z.2.1,x)) (by fun_prop)).of_le (by norm_num)
  rw [h_read_rep (changeJet_rep (hu (i,j)) hc).1 hc.continuous x]
  simp [zoom,shiftPoint,shiftDiff,slotsOf,smul_add,← add_assoc,smul_comm z.1.1 (χ.val x)]

end Dust.Spectral.Spatial
#print axioms Dust.Spectral.Spatial.h_shift_metric_expr
