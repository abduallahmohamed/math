import Ring.ShiftJetField
noncomputable section
open Dust.Finite Filter Topology
namespace Dust.Spectral.Spatial
variable {r : ℝ}
set_option maxHeartbeats 900000

def shiftTrace (χ : ShiftCut r) (w : Space) (G : Metric) (I : Tensor)
    (i j : Index) (x : Space) :=
  ∑ a, ∑ l, I a l * shiftPartial χ w a (shiftPartial χ w l (fun z => G z i j)) x

def shiftRhs (χ : ShiftCut r) (w : Space) (δ : ℝ) (G N : Metric)
    (x : Space) (i j : Index) :=
  let I := (trialMetric δ G x)⁻¹
  N x i j + (metricTraceD2 G Dust.flat i j x - shiftTrace χ w G I i j x) +
    2 * δ^2 * quadRic (shiftJetField χ w G x) I i j 0

theorem shift_trace_eq (χ : ShiftCut r) {w : Space} {g : Metric}
    (hn : ∀ x, 1 + fderiv ℝ χ.val x w ≠ 0)
    (hg : ∀ i j, ContDiff ℝ 2 (fun q => g q i j)) (I : Tensor) (i j : Index) (x : Space) :
    shiftTrace χ w (g ∘ shiftPoint χ w) I i j x =
      metricTraceD2 g I i j (shiftPoint χ w x) := by
  unfold shiftTrace metricTraceD2
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_
  exact congrArg (fun z => I a l * z) (shift_second_eq χ hn a l (hg i j) x)

theorem shift_rhs_eq (χ : ShiftCut r) {w : Space} {δ : ℝ} {g M : Metric}
    (hn : ∀ x, 1 + fderiv ℝ χ.val x w ≠ 0)
    (hg : ∀ i j, ContDiff ℝ 2 (fun q => g q i j))
    (he : ∀ x i j, spaceLap (fun z => g z i j) x = zoomRhs δ g M x i j)
    (x : Space) (i j : Index) :
    spaceLap (fun z => (g ∘ shiftPoint χ w) z i j) x =
      shiftRhs χ w δ (g ∘ shiftPoint χ w) (M ∘ shiftPoint χ w) x i j := by
  have h := he (shiftPoint χ w x) i j
  unfold zoomRhs at h
  unfold shiftRhs
  dsimp only
  rw [shift_trace_eq χ hn hg,shift_quad_eq χ g x (hn x) hg,traceD2_flat]
  rw [traceD2_flat] at h
  let I := (trialMetric δ g (shiftPoint χ w x))⁻¹
  change _ = M (shiftPoint χ w x) i j + (_ - metricTraceD2 g I i j (shiftPoint χ w x)) +
    2 * δ^2 * quadRic g I i j (shiftPoint χ w x)
  dsimp only [I]
  linear_combination h

end Dust.Spectral.Spatial
