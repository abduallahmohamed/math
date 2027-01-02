import Ring.LabelField
noncomputable section
open Dust.Finite TemperedDistribution LineDeriv Laplacian
namespace Dust.Spectral
variable {s t : ℝ} {f : XY → ℝ} {x : Coeff}
set_option maxHeartbeats 950000

theorem Represents.iterated_lap (k : ℕ) {hs : 1 < s} (hx : Represents hs x f)
    (hl : 1 < s-2*k) (hf : ContDiff ℝ (↑(2*k : ℕ)) f) :
    ∃ (r : ℝ) (hr : 1 < r) (y : Coeff), Represents hr y (labelLap^[k] f) ∧
      represent r y = (fun g : Field => Δ g)^[k] (represent s x) := by
  induction k generalizing s x f with
  | zero => exact ⟨s,hs,x,hx,rfl⟩
  | succ k ih =>
    rw [Nat.cast_succ] at hl
    rw [Nat.mul_succ] at hf
    obtain ⟨z,hz,he⟩ := hx.label_lap (by linarith [(Nat.cast_nonneg (α:=ℝ) k)])
      (hf.of_le (by push_cast; exact le_add_self))
    obtain ⟨r,hr,y,hy,he'⟩ := ih hz (by linarith) (labelLap_diff hf)
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply]
    exact ⟨r,hr,y,hy,by rw [he',he]⟩

theorem plane_lap_gain (k : ℕ) {hs : 1 < s} {ht : 1 < t}
    (hl : 1 < s-2*k) (hf : ContDiff ℝ (↑(2*k : ℕ)) f) (hp : PlaneValue hs f)
    (hy : PlaneValue ht (labelLap^[k] f)) :
    PlaneValue (show 1 < t+2*k by linarith [(Nat.cast_nonneg (α:=ℝ) k)]) f := by
  obtain ⟨x,hx⟩ := plane_realize hp
  obtain ⟨y,hy⟩ := plane_realize hy
  obtain ⟨r,hr,z,hz,he⟩ := hx.iterated_lap k hl hf
  obtain ⟨L,hL⟩ := lap_iterate_upgrade k s t
  exact (hx.raise _ (hL x y (he.symm.trans (hz.field_eq hy)))).plane
end Dust.Spectral
