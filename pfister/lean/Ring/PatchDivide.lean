import Ring.PatchSqrt
import Ring.PatchInverse
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 280000

open Filter Topology
variable {s : ℝ}

variable {r : ℝ} {hs : 3/2 < s} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E}

variable {f g : E → Space → ℝ}

theorem LocalPatch.inverse_one (hf : LocalPatch hs 0 r x f)
    (hr : 1 ≤ r) (h0 : ∀ p, f x p = 1) : LocalPatch hs 0 r x (fun y p => (f y p)⁻¹) := by
  have he : (-f) x = -1 := by funext p; simp [h0]
  apply (hf.neg.reciprocal hr he).neg.congr
  filter_upwards with y
  funext p
  simp

theorem LocalPatch.inverse_initial (hf : LocalPatch hs 0 r x f)
    (hr : 1 ≤ r) (h0 : ∀ p, f x p ≠ 0)
    (hi : LocalPatch hs 0 r x (fun _ p => (f x p)⁻¹)) :
    LocalPatch hs 0 r x (fun y p => (f y p)⁻¹) := by
  have he := (hf.mul hi).inverse_one hr (by intro p; exact mul_inv_cancel₀ (h0 p))
  apply (he.mul hi).congr
  filter_upwards with y
  funext p
  simp only [Pi.mul_apply,mul_inv_rev,inv_inv]
  rw [mul_comm,← mul_assoc,inv_mul_cancel₀ (h0 p),one_mul]

theorem LocalPatch.sq (hf : LocalPatch hs 0 r x f) :
    LocalPatch hs 0 r x (fun y p => f y p ^ 2) := by
  apply (hf.mul hf).congr
  filter_upwards with y
  funext p
  simp [pow_two]

theorem LocalPatch.quot (hf : LocalPatch hs 0 r x f)
    (hi : LocalPatch hs 0 r x (fun y p => (g y p)⁻¹)) :
    LocalPatch hs 0 r x (fun y p => f y p / g y p) := by
  apply (hf.mul hi).congr
  filter_upwards with y
  funext p
  simp [div_eq_mul_inv]

end Dust.Spectral.Spatial
