import Ring.NewtonSmooth
import Ring.RelMotion

/-! The mass equation in label coordinates. The clock factor is uᵀ, R is
the physical radius, and J is the determinant of the meridional label map. -/
noncomputable section
open Dust.Finite Dust.Clock Real Set MeasureTheory
open scoped ContDiff
namespace Dust.RelMotion

def massFactor (g : Tensor) (γ R ε J : ℝ) := √(-g.det) * γ * R * ε^2 * J

/-- Smooth continuation of ρ/δ² at zero strength, using M₀ = πδ². -/
def scaledDensity (g : Tensor) (γ R ε J w : ℝ) := w / (2 * massFactor g γ R ε J)

def restDensity (δ : ℝ) (g : Tensor) (γ R ε J w : ℝ) :=
  δ^2 * scaledDensity g γ R ε J w

structure MassRegular (g : Tensor) (γ R ε J : ℝ) : Prop where
  det : g.det < 0
  clock : 0 < γ
  radius : 0 < R
  width : 0 < ε
  jac : 0 < J

variable {δ γ R ε J w : ℝ} {g : Tensor}

lemma flat_det : flat.det = -1 := by
  rw [flat, Matrix.det_diagonal, Fin.prod_univ_four]
  norm_num

theorem scaled_flat (R ε J w : ℝ) :
    scaledDensity flat 1 R ε J w = w / (2 * R * ε^2 * J) := by
  simp only [scaledDensity,massFactor,flat_det,neg_neg,sqrt_one,one_mul,mul_assoc]

theorem rest_zero (g : Tensor) (γ R ε J w : ℝ) :
    restDensity 0 g γ R ε J w = 0 := by simp [restDensity]

theorem scaled_of_nonzero (hδ : δ ≠ 0) (g : Tensor) (γ R ε J w : ℝ) :
    restDensity δ g γ R ε J w / δ^2 = scaledDensity g γ R ε J w := by
  unfold restDensity
  field_simp

namespace MassRegular
variable (h : MassRegular g γ R ε J)
include h

lemma factor_pos : 0 < massFactor g γ R ε J :=
  mul_pos (mul_pos (mul_pos (mul_pos (sqrt_pos.mpr (neg_pos.mpr h.det)) h.clock)
    h.radius) (sq_pos_of_pos h.width)) h.jac

theorem scaled_nonneg (hw : 0 ≤ w) : 0 ≤ scaledDensity g γ R ε J w :=
  div_nonneg hw (mul_pos (by norm_num) h.factor_pos).le

theorem rest_nonneg (hw : 0 ≤ w) (δ : ℝ) : 0 ≤ restDensity δ g γ R ε J w :=
  mul_nonneg (sq_nonneg δ) (h.scaled_nonneg hw)

theorem scaled_pos_iff (w : ℝ) : 0 < scaledDensity g γ R ε J w ↔ 0 < w := by
  simp only [scaledDensity,lt_div_iff₀ (mul_pos (by norm_num : (0:ℝ) < 2) h.factor_pos),zero_mul]

theorem rest_pos_iff (hδ : δ ≠ 0) (w : ℝ) : 0 < restDensity δ g γ R ε J w ↔ 0 < w := by
  rw [restDensity,mul_pos_iff_of_pos_left (sq_pos_of_ne_zero hδ),h.scaled_pos_iff]

theorem scaled_mass (w : ℝ) :
    scaledDensity g γ R ε J w * massFactor g γ R ε J = w / 2 := by
  have hp := h.factor_pos
  unfold scaledDensity
  field_simp

theorem mass_law (δ w : ℝ) :
    restDensity δ g γ R ε J w * √(-g.det) * γ * R * ε^2 * J =
      (π * δ^2) * w / (2*π) := by
  have hs := h.scaled_mass w
  unfold massFactor at hs
  unfold restDensity
  rw [show π * δ^2 * w / (2*π) = δ^2 * (w / 2) by field_simp,← hs]
  ring

end MassRegular

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k : WithTop ℕ∞} {x : E} {G : E → Tensor} {d c r e j f : E → ℝ}

lemma tensor_det_smooth (hg : ∀ i l, ContDiffAt ℝ k (fun y => G y i l) x) :
    ContDiffAt ℝ k (fun y => (G y).det) x := by
  simp only [Matrix.det_apply,Units.smul_def,← Int.cast_smul_eq_zsmul ℝ,smul_eq_mul]
  apply ContDiffAt.sum
  intro σ _
  simp only [Fin.prod_univ_four]
  exact contDiffAt_const.mul ((((hg _ _).mul (hg _ _)).mul (hg _ _)).mul (hg _ _))

theorem scaled_smooth (hg : ∀ i l, ContDiffAt ℝ k (fun y => G y i l) x)
    (hc : ContDiffAt ℝ k c x) (hr : ContDiffAt ℝ k r x)
    (he : ContDiffAt ℝ k e x) (hj : ContDiffAt ℝ k j x) (hf : ContDiffAt ℝ k f x)
    (h : MassRegular (G x) (c x) (r x) (e x) (j x)) :
    ContDiffAt ℝ k (fun y => scaledDensity (G y) (c y) (r y) (e y) (j y) (f y)) x := by
  have hs := (tensor_det_smooth hg).neg.sqrt (neg_ne_zero.mpr h.det.ne)
  have hm : ContDiffAt ℝ k (fun y => massFactor (G y) (c y) (r y) (e y) (j y)) x :=
    (((hs.mul hc).mul hr).mul (he.pow 2)).mul hj
  exact hf.fun_div ((contDiffAt_const (c:=(2:ℝ))).mul hm)
    (mul_ne_zero two_ne_zero h.factor_pos.ne')

theorem rest_smooth (hd : ContDiffAt ℝ k d x)
    (hg : ∀ i l, ContDiffAt ℝ k (fun y => G y i l) x)
    (hc : ContDiffAt ℝ k c x) (hr : ContDiffAt ℝ k r x)
    (he : ContDiffAt ℝ k e x) (hj : ContDiffAt ℝ k j x) (hf : ContDiffAt ℝ k f x)
    (h : MassRegular (G x) (c x) (r x) (e x) (j x)) :
    ContDiffAt ℝ k (fun y => restDensity (d y) (G y) (c y) (r y) (e y) (j y) (f y)) x :=
  (hd.pow 2).mul (scaled_smooth hg hc hr he hj hf h)
end

section
variable {G : XY → Tensor} {c r j : XY → ℝ}
  (h : ∀ x ∈ closedRegion 2, MassRegular (G x) (c x) (r x) ε (j x))
include h

/-- Exact support on the label plane, including the vacuum outside the tube. -/
theorem label_support (hδ : δ ≠ 0) :
    {x | 0 < restDensity δ (G x) (c x) (r x) ε (j x) (density x)} =
      {x | rad x < 1} := by
  ext x
  change 0 < restDensity δ (G x) (c x) (r x) ε (j x) (density x) ↔ rad x < 1
  by_cases hx : rad x < 1
  · have hd : 0 < density x := normalizedWeight_spec.1.pos _
      ⟨sqrt_nonneg _,hx⟩
    have hm := Spectral.small_source_disk (density_support (Function.mem_support.mpr hd.ne'))
    exact iff_of_true (((h x hm).rest_pos_iff hδ _).mpr hd) hx
  · have hd : density x = 0 := normalizedWeight_spec.1.vacuum _ (le_of_not_gt hx)
    simp [restDensity,scaledDensity,hd,hx]

/-- Integrate the pulled-back time-slice mass over the labels and azimuth.
Transferring this identity to physical space also requires the chart
change-of-variables theorem. -/
theorem label_mass (δ : ℝ) :
    (2 * π) * (∫ x : XY, restDensity δ (G x) (c x) (r x) ε (j x) (density x) *
      massFactor (G x) (c x) (r x) ε (j x)) = π * δ^2 := by
  have hi (x : XY) : restDensity δ (G x) (c x) (r x) ε (j x) (density x) *
      massFactor (G x) (c x) (r x) ε (j x) = (δ^2/2) * density x := by
    by_cases hx : density x = 0
    · simp [restDensity,scaledDensity,hx]
    have hm := h x (Spectral.small_source_disk (density_support (Function.mem_support.mpr hx)))
    rw [restDensity,mul_assoc,hm.scaled_mass]
    ring
  simp_rw [hi]
  rw [integral_const_mul,density_mass]
  ring

end

/-- Arbitrary values of chart data outside the disk do not affect smooth
matching to vacuum, even at zero strength. -/
theorem label_smooth {G : XY → Tensor} {c r j : XY → ℝ}
    (hg : ∀ x ∈ closedRegion 2, ∀ i l, ContDiffAt ℝ ∞ (fun y => G y i l) x)
    (hc : ∀ x ∈ closedRegion 2, ContDiffAt ℝ ∞ c x)
    (hr : ∀ x ∈ closedRegion 2, ContDiffAt ℝ ∞ r x)
    (hj : ∀ x ∈ closedRegion 2, ContDiffAt ℝ ∞ j x)
    (h : ∀ x ∈ closedRegion 2, MassRegular (G x) (c x) (r x) ε (j x)) (δ : ℝ) :
    ContDiff ℝ ∞ (fun x => scaledDensity (G x) (c x) (r x) ε (j x) (density x)) ∧
    ContDiff ℝ ∞ (fun x => restDensity δ (G x) (c x) (r x) ε (j x) (density x)) := by
  suffices hs : ContDiff ℝ ∞ (fun x => scaledDensity (G x) (c x) (r x) ε (j x) (density x)) from
    ⟨hs,(contDiff_const (c:=δ^2)).mul hs⟩
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ closedRegion 2
  · exact scaled_smooth (hg x hx) (hc x hx) (hr x hx) contDiffAt_const (hj x hx)
      density_smooth.contDiffAt (h x hx)
  · apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [(compact_closedRegion 2).isClosed.isOpen_compl.mem_nhds hx] with y hy
    have hd : density y = 0 := by
      by_contra hn
      exact hy (Spectral.small_source_disk (density_support (Function.mem_support.mpr hn)))
    simp [scaledDensity,hd]

end Dust.RelMotion
