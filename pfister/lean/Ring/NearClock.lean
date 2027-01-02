import Ring.NearPatch
import Ring.PatchClock
noncomputable section
open Filter Topology Dust.RelMotion
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 450000
variable {s r : ℝ} {hs : 3/2 < s} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {A C D : E → Space → ℝ} {δ L : E → ℝ}

/-- The normalization of the clock is needed only at the reference state. -/
theorem near_patch_clock (hr : 1 ≤ r) (hd : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ δ z)
    (hl : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ L z) (h0 : δ x = 0)
    (ha : ∀ᶠ z in 𝓝 x, LocalPatch hs 0 r z A)
    (hc : ∀ᶠ z in 𝓝 x, LocalPatch hs 0 r z C)
    (hd' : ∀ᶠ z in 𝓝 x, LocalPatch hs 0 r z D)
    (ha0 : ∀ p, A x p = -1) (hc0 : ∀ p, 0 < C x p)
    (hi : LocalPatch hs 0 r x (fun _ p => (C x p)⁻¹)) :
    ∀ᶠ z in 𝓝 x,
      LocalPatch hs 0 r z (fun y p => clockFactor (δ y) (L y) (A y p) (C y p) (D y p)) ∧
      LocalPatch hs 0 r z (fun y p => angularRate (δ y) (L y) (A y p) (C y p) (D y p)) := by
  let F := fun y p => δ y ^ 2 * D y p ^ 2 - A y p * C y p
  have hF : ∀ᶠ z in 𝓝 x, LocalPatch hs 0 r z F := by
    filter_upwards [hd,hd',ha,hc] with z dz d' a c
    exact (d'.sq.scale (dz.pow 2)).sub (a.mul c)
  have he (p) : F x p = C x p := by simp [F,h0,ha0]
  have hf := near_inverse_initial hF hr (by intro p; rw [he]; exact (hc0 p).ne')
    (by simp only [he]; exact hi)
  have hlo : ∀ᶠ z in 𝓝 x, LocalPatch hs 0 r z (fun y _ => L y) := by
    filter_upwards [hl] with z hz
    apply ((localPatch_one hs hr z).scale hz).congr
    filter_upwards with y
    funext p
    simp
  have hsq : ∀ᶠ z in 𝓝 x, LocalPatch hs 0 r z
      (fun y p => clockSquare (δ y) (L y) (A y p) (C y p) (D y p)) := by
    filter_upwards [hc,hlo,hd,hf] with z cz lz dz fz
    exact (cz.add (lz.sq.scale (dz.pow 2))).quot (g := F) fz
  have hsq0 (p) : clockSquare (δ x) (L x) (A x p) (C x p) (D x p) = 1 := by
    simp [clockSquare,h0,ha0,(hc0 p).ne']
  have hg := near_sqrt_one hsq hr hsq0
  have hgi := near_inverse_one hg hr (by intro p; rw [hsq0,Real.sqrt_one])
  have hci := near_inverse_initial hc hr (fun p => (hc0 p).ne') hi
  filter_upwards [hg,hlo,hgi,hd',hci] with z gz lz iz dz cz
  exact ⟨gz,((lz.quot iz).sub dz).quot cz⟩

end Dust.Spectral.Spatial
