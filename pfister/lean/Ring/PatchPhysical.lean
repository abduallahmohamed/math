import Ring.PatchClockData
import Ring.PatchClock
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 280000

open Filter Topology
variable {s : ℝ}

variable {r : ℝ} {hs : 3/2 < s} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E}

open Dust.Finite Dust.RelMotion

structure MatterInputs (hs : 3/2 < s) (r : ℝ) (x : E) (R J : E → Space → ℝ)
    (V : E → Space → XY) (H : E → Space → Tensor) : Prop where
  radius : LocalPatch hs 0 r x R
  area : LocalPatch hs 0 r x J
  v₁ : LocalPatch hs 0 r x (fun y p => (V y p).1)
  v₂ : LocalPatch hs 0 r x (fun y p => (V y p).2)
  metric : ∀ i j, LocalPatch hs 0 r x (fun y p => H y p i j)
  positive : ∀ p, 0 < R x p
  regular : ∀ p, J x p ≠ 0
  radiusInv : LocalPatch hs 0 r x (fun _ p => (R x p)⁻¹)
  areaInv : LocalPatch hs 0 r x (fun _ p => (J x p)⁻¹)

variable {δ L : E → ℝ} {R J w : E → Space → ℝ} {V : E → Space → XY} {H : E → Space → Tensor}

theorem patch_physical (hr : 1 ≤ r) (hd : ContDiffAt ℝ ∞ δ x)
    (hl : ContDiffAt ℝ ∞ L x) (h0 : δ x = 0)
    (h : MatterInputs hs r x R J V H) (hw : LocalPatch hs 0 r x w) (ε : ℝ) :
    let v := fun y p => fourVelocity (δ y) (R y p) (L y) (V y p) (H y p)
    let γ := fun y p => gammaAt (δ y) (R y p) (L y) (V y p) (H y p)
    (∀ i, LocalPatch hs 0 r x (fun y p => v y p i)) ∧
    LocalPatch hs 0 r x (fun y p => scaledDensity (RelMotion.perturbed (δ y) (H y p))
      (γ y p) (R y p) ε (J y p) (w y p)) := by
  intro v γ
  obtain ⟨ha,hc,hD,hg⟩ := patch_coefficients (V := V) (H := H) hr hd h.radius h.v₁ h.v₂ h.metric
  have hci : LocalPatch hs 0 r x (fun _ p => (coeffC (δ x) (R x p) (H x p))⁻¹) := by
    simp only [h0,coeffC_zero,← inv_pow]
    exact h.radiusInv.sq
  obtain ⟨hγ,ha'⟩ := patch_clock hr hd hl h0 ha hc hD (by simp [h0])
    (by intro p; simpa [h0] using sq_pos_of_pos (h.positive p)) hci

  constructor
  · intro i
    fin_cases i <;> simp [v,fourVelocity,RelMotion.velocity]
    · exact hγ
    · exact hγ.mul (h.v₁.scale hd)
    · exact hγ.mul ((h.radius.scale hd).mul ha')
    · exact hγ.mul (h.v₂.scale hd)
  have hg0 : ∀ p, γ x p = 1 := by
    intro p
    unfold γ
    rw [h0]
    exact (clock_initial (h.positive p) _ _ _).2.1
  have hγ' : LocalPatch hs 0 r x γ := hγ
  have hi := hγ'.inverse_one hr hg0
  have hr' := h.radius.inverse_initial hr (fun p => (h.positive p).ne') h.radiusInv
  have hj := h.area.inverse_initial hr h.regular h.areaInv
  have det := (patch_det (G := fun y p => RelMotion.perturbed (δ y) (H y p)) hr hg).neg
  have det0 (p : Space) : -(RelMotion.perturbed (δ x) (H x p)).det = 1 := by
    rw [h0,perturbed_zero,flat_det,neg_neg]
  have hdet := (det.sqrt_one hr det0).inverse_one hr
    (by intro p; rw [show (-fun y p => (RelMotion.perturbed (δ y) (H y p)).det) x p = 1 from det0 p,
      Real.sqrt_one])
  apply ((hw.mul (((hdet.mul hi).mul hr').mul hj)).scale
    (contDiffAt_const (c := (2 * ε^2)⁻¹))).congr
  filter_upwards with y
  funext p
  simp only [Pi.smul_apply,smul_eq_mul,Pi.mul_apply,Pi.neg_apply,scaledDensity,massFactor,
    div_eq_mul_inv,mul_inv_rev]
  ring

end Dust.Spectral.Spatial
