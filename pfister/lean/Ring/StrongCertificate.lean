import Ring.StrongFlux
import Ring.RingRegularity

noncomputable section
open MeasureTheory Dust.Finite
namespace Dust.Spectral
variable {r : ℝ} {u : XY → XY} {ε : ℝ} {hr : 1 < r-1}
set_option maxHeartbeats 1000000

def fromGradients (hr : 1 < r-1) (f g e : Coeff)
    (fx : ∀ p, sobolevEmbed hr (partialOp r 0 f) p = ((fderiv ℝ u (xy p) (1,0)).1 : ℂ))
    (fy : ∀ p, sobolevEmbed hr (partialOp r 1 f) p = ((fderiv ℝ u (xy p) (0,1)).1 : ℂ))
    (gx : ∀ p, sobolevEmbed hr (partialOp r 0 g) p = ((fderiv ℝ u (xy p) (1,0)).2 : ℂ))
    (gy : ∀ p, sobolevEmbed hr (partialOp r 1 g) p = ((fderiv ℝ u (xy p) (0,1)).2 : ℂ))
    (he : ∀ p, sobolevEmbed hr e p = (driftCoeff u ε (xy p) : ℂ)) :
    StrongChart hr u ε where
  a := partialOp r 1 (-g)
  b := partialOp r 1 f
  c := -partialOp r 0 (-g)
  d := -partialOp r 0 f
  e := e
  ac := rotated_solenoidal r (-g)
  bd := rotated_solenoidal r f
  ha := by intro p; simp [gy,defectX,cofX]
  hb := by intro p; simp [fy,defectZ,cofZ]
  hc := by intro p; simp [gx,defectX,cofX]
  hd := by intro p; simp [fx,defectZ,cofZ]
  he := he

namespace StrongChart
variable (C : StrongChart hr u ε)

def columnCost (hr : 1 < r-1) (a b : Coeff) :=
  ‖strongMul hr‖ * ‖a‖ * ‖partialOp r 0‖ + ‖strongMul hr‖ * ‖b‖ * ‖partialOp r 1‖

def budget := columnCost hr C.a C.c + columnCost hr C.b C.d +
  ‖strongMul hr‖ * ‖C.e‖ * ‖down r‖

theorem budget_bound : ‖C.correctionOp‖ ≤ C.budget := by
  apply C.correction_bound.trans
  refine add_le_add ?_ le_rfl
  apply ContinuousLinearMap.opNorm_le_bound _ (by unfold columnCost; positivity)
  intro x
  rw [add_mul]
  apply (norm_add_le _ _).trans
  exact add_le_add (((columnOp hr C.a C.c).le_opNorm x.1).trans
    (mul_le_mul (column_bound hr _ _) (norm_fst_le x) (norm_nonneg _) (by unfold columnCost; positivity)))
    (((columnOp hr C.b C.d).le_opNorm x.2).trans
    (mul_le_mul (column_bound hr _ _) (norm_snd_le x) (norm_nonneg _) (by unfold columnCost; positivity)))

theorem regular {n : ℕ} {k : NNReal} {s : Set XY} {w F G : XY → ℝ}
    (h : LocalChart u k s) (he : 0 ≤ ε) (he' : ε ≤ 1/24)
    (hl : HasLift (show 0 ≤ r by linarith) n u s w ε F G)
    (hb : ∃ b : Pair, Forcing u s w ε F G (realize (r-1) b))
    (hc : ‖(qAction n r).op‖ * C.budget < 1) :
    ∃ v : Pair, RealPair v (localized u F) (localized u G) ∧ Regular r (realize 0 v) := by
  obtain ⟨M,D,hm,hd,_⟩ := weak_chart h he he'
  obtain ⟨v,hv,hg⟩ := hl
  exact ⟨v,hv,hg ⟨hb,M,D,C.correctionOp,hm,hd,
    (mul_le_mul_of_nonneg_left C.budget_bound (norm_nonneg _)).trans_lt hc,
    C.compatible hm hd⟩⟩
end StrongChart
end Dust.Spectral
