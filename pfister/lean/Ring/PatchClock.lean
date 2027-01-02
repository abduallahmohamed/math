import Ring.PatchDivide
import Ring.ClockRoot
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 280000

open Filter Topology
variable {s : ℝ}

variable {r : ℝ} {hs : 3/2 < s} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E}

open Dust.RelMotion
variable {A C D : E → Space → ℝ} {δ L : E → ℝ}

theorem patch_clock (hr : 1 ≤ r) (hd : ContDiffAt ℝ ∞ δ x)
    (hl : ContDiffAt ℝ ∞ L x) (h0 : δ x = 0)
    (ha : LocalPatch hs 0 r x A) (hc : LocalPatch hs 0 r x C) (hd' : LocalPatch hs 0 r x D)
    (ha0 : ∀ p, A x p = -1) (hc0 : ∀ p, 0 < C x p)
    (hi : LocalPatch hs 0 r x (fun _ p => (C x p)⁻¹)) :
    LocalPatch hs 0 r x (fun y p => clockFactor (δ y) (L y) (A y p) (C y p) (D y p)) ∧
    LocalPatch hs 0 r x (fun y p => angularRate (δ y) (L y) (A y p) (C y p) (D y p)) := by
  let F := fun y p => δ y ^ 2 * D y p ^ 2 - A y p * C y p
  have hF : LocalPatch hs 0 r x F := (hd'.sq.scale (hd.pow 2)).sub (ha.mul hc)
  have he (p) : F x p = C x p := by simp [F,h0,ha0]
  have hf := hF.inverse_initial hr (by intro p; rw [he]; exact (hc0 p).ne')
    (by simp only [he]; exact hi)
  have hlo : LocalPatch hs 0 r x (fun y _ => L y) := by
    apply ((localPatch_one hs hr x).scale hl).congr
    filter_upwards with y
    funext p
    simp

  have hsq : LocalPatch hs 0 r x (fun y p => clockSquare (δ y) (L y) (A y p) (C y p) (D y p)) :=
    (hc.add (hlo.sq.scale (hd.pow 2))).quot (g := F) hf
  have hsq0 (p) : clockSquare (δ x) (L x) (A x p) (C x p) (D x p) = 1 := by
    simp [clockSquare,h0,ha0,(hc0 p).ne']
  have hg := hsq.sqrt_one hr hsq0
  have hgi := hg.inverse_one hr (by intro p; rw [hsq0,Real.sqrt_one])
  have hci := hc.inverse_initial hr (fun p => (hc0 p).ne') hi
  exact ⟨hg,((hlo.quot hgi).sub hd').quot hci⟩

end Dust.Spectral.Spatial
