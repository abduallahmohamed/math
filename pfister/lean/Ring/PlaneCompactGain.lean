import Ring.PlaneLocalRep
import Ring.FiniteFourier
import Ring.LabelField

noncomputable section
open Dust.Finite MeasureTheory TemperedDistribution LineDeriv Laplacian
namespace Dust.Spectral

/-- A compact C¹ label field has its classical directions as distributional
derivatives irrespective of the orders used to represent the two fields. -/
theorem plane_rep_direction {s t : ℝ} {f : XY → ℝ} {x y : Coeff} (v : Plane)
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (hx : PlaneRep s x f) (hy : PlaneRep t y (labelDir (Finite.xy v) f)) :
    ∂_{v} (represent s x) = represent t y := by
  obtain ⟨a,ha,hA⟩ := hx
  obtain ⟨b,hb,hB⟩ := hy
  have hz (c : Coeff) : represent 0 c = (c : Field) := (represented 0 c _).mpr (by simp)
  rw [ha,hb,hz,hz]
  let F := Complex.ofRealCLM ∘ f ∘ Finite.xy
  have hF : ContDiff ℝ 1 F :=
    Complex.ofRealCLM.contDiff.comp (hf.comp Finite.xy.contDiff)
  have hK : HasCompactSupport F :=
    (hc.comp_homeomorph Finite.xy.toHomeomorph).comp_left rfl
  refine finite_diff_field hF hK v hA ?_
  filter_upwards [hB] with p hp
  rw [hp]
  have hd := hf.differentiable one_ne_zero
  unfold F
  rw [fderiv_comp _ Complex.ofRealCLM.differentiableAt
      ((hd _).comp _ Finite.xy.differentiableAt),
    fderiv_comp _ (hd _) Finite.xy.differentiableAt,Complex.ofRealCLM.fderiv,Finite.xy.fderiv]
  rfl

/-- Recover the label field at order s from order zero and its two first
derivatives at order s-1, with one bounded operator independent of the field. -/
theorem plane_compact_gain (s : ℝ) :
    ∃ A : Coeff × (Fin 2 → Coeff) →L[ℝ] Coeff, ∀ (f : XY → ℝ) x (y : Fin 2 → Coeff),
      ContDiff ℝ 1 f → HasCompactSupport f → PlaneRep 0 x f →
      (∀ i : Fin 2, PlaneRep (s-1) (y i) (labelDir (Finite.xy (axes i)) f)) →
      PlaneRep s (A (x,y)) f := by
  obtain ⟨L,hL⟩ := lap_upgrade 0 (s-1-1)
  rw [show s-1-1+2 = s by ring] at hL
  let D : (Fin 2 → Coeff) →L[ℝ] Coeff :=
    (partialOp (s-1) 0).comp (.proj 0) + (partialOp (s-1) 1).comp (.proj 1)
  refine ⟨L.comp ((ContinuousLinearMap.id ℝ Coeff).prodMap D),?_⟩
  intro f x y hf hc hx hy
  have h (i : Fin 2) := plane_rep_direction (axes i) hf hc hx (hy i)
  have hΔ : Δ (represent 0 x) = represent (s-1-1) (D y) := by
    change _ = represent (s-1-1) (partialOp (s-1) 0 (y 0) + partialOp (s-1) 1 (y 1))
    rw [laplacian_eq_sum axes,Fin.sum_univ_two,map_add,h 0,h 1]
    unfold partialOp
    rw [(partial_exists (s-1) (axes 0)).choose_spec,(partial_exists (s-1) (axes 1)).choose_spec]
  obtain ⟨a,ha,hA⟩ := hx
  exact ⟨a,(hL x (D y) hΔ).trans ha,hA⟩

end Dust.Spectral
