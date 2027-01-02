import Ring.PatchPhysical
import Ring.NearPatch
import Ring.NearClock
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 750000

open Filter Topology
variable {s : ℝ}

variable {r : ℝ} {hs : 3/2 < s} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E}

open Dust.Finite Dust.RelMotion

structure MatterPatches (hs : 3/2 < s) (r : ℝ) (x : E) (R J : E → Space → ℝ)
    (V : E → Space → XY) (H : E → Space → Tensor) : Prop where
  radius : LocalPatch hs 0 r x R
  area : LocalPatch hs 0 r x J
  v₁ : LocalPatch hs 0 r x (fun y p => (V y p).1)
  v₂ : LocalPatch hs 0 r x (fun y p => (V y p).2)
  metric : ∀ i j, LocalPatch hs 0 r x (fun y p => H y p i j)

variable {δ L : E → ℝ} {R J w : E → Space → ℝ} {V : E → Space → XY} {H : E → Space → Tensor}

/-- The center controls the signs and inverses. Nearby points require only
the local representations of the input fields. -/
theorem near_patch_physical (hr : 1 ≤ r) (hd : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ δ z)
    (hl : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ L z) (h0 : δ x = 0)
    (h : MatterInputs hs r x R J V H) (hw : ∀ᶠ z in 𝓝 x, LocalPatch hs 0 r z w)
    (hnear : ∀ᶠ z in 𝓝 x, MatterPatches hs r z R J V H) (ε : ℝ) :
    let v := fun y p => fourVelocity (δ y) (R y p) (L y) (V y p) (H y p)
    let γ := fun y p => gammaAt (δ y) (R y p) (L y) (V y p) (H y p)
    ∀ᶠ z in 𝓝 x, (∀ i, LocalPatch hs 0 r z (fun y p => v y p i)) ∧
      LocalPatch hs 0 r z (fun y p => scaledDensity (RelMotion.perturbed (δ y) (H y p))
        (γ y p) (R y p) ε (J y p) (w y p)) := by
  intro v γ
  have hc := (hd.and hnear).mono fun _ hz =>
    patch_coefficients (V := V) (H := H) hr hz.1 hz.2.radius hz.2.v₁ hz.2.v₂ hz.2.metric
  have hci : LocalPatch hs 0 r x (fun _ p => (coeffC (δ x) (R x p) (H x p))⁻¹) := by
    simp only [h0,coeffC_zero,← inv_pow]
    exact h.radiusInv.sq
  have ht := near_patch_clock hr hd hl h0 (hc.mono fun _ hz => hz.1)
    (hc.mono fun _ hz => hz.2.1) (hc.mono fun _ hz => hz.2.2.1) (by simp [h0])
    (by intro p; simpa [h0] using sq_pos_of_pos (h.positive p)) hci
  have hg0 : ∀ p, γ x p = 1 := by
    intro p
    unfold γ
    rw [h0]
    exact (clock_initial (h.positive p) _ _ _).2.1
  have hγ : ∀ᶠ z in 𝓝 x, LocalPatch hs 0 r z γ := ht.mono fun _ hz => hz.1
  have hi := near_inverse_one hγ hr hg0
  have hr' := near_inverse_initial (hnear.mono fun _ hz => hz.radius) hr
    (fun p => (h.positive p).ne') h.radiusInv
  have hj := near_inverse_initial (hnear.mono fun _ hz => hz.area) hr h.regular h.areaInv
  have det := hc.mono fun _ hz =>
    (patch_det (G := fun y p => RelMotion.perturbed (δ y) (H y p)) hr hz.2.2.2).neg
  have det0 (p : Space) : -(RelMotion.perturbed (δ x) (H x p)).det = 1 := by
    rw [h0,perturbed_zero,flat_det,neg_neg]
  have hdet := near_inverse_one (near_sqrt_one det hr det0) hr
    (by intro p; rw [show (-fun y p => (RelMotion.perturbed (δ y) (H y p)).det) x p = 1 from det0 p,
      Real.sqrt_one])
  filter_upwards [hd,ht,hnear,hw,hi,hr',hj,hdet] with z hd' ht' hp hw' hi' hR hJ hD
  constructor
  · intro i
    fin_cases i <;> simp [v,fourVelocity,RelMotion.velocity]
    · exact ht'.1
    · exact ht'.1.mul (hp.v₁.scale hd')
    · exact ht'.1.mul ((hp.radius.scale hd').mul ht'.2)
    · exact ht'.1.mul (hp.v₂.scale hd')
  apply ((hw'.mul (((hD.mul hi').mul hR).mul hJ)).scale
    (contDiffAt_const (c := (2 * ε^2)⁻¹))).congr
  filter_upwards with y
  funext p
  simp only [Pi.smul_apply,smul_eq_mul,Pi.mul_apply,Pi.neg_apply,scaledDensity,massFactor,
    div_eq_mul_inv,mul_inv_rev]
  ring

end Dust.Spectral.Spatial
