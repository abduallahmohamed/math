import Ring.Motion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace Dust.Tube
open Real
variable (T : Tube) (a : Disk)
def lap (t : ℝ) := rotation (t * T.rate (radiusSq a)) a

@[simp] theorem initial : T.lap a 0 = a := by
  ext i
  fin_cases i <;> simp [lap, rotation]

theorem lap_deriv (t : ℝ) : HasDerivAt (T.lap a) (T.turn (T.lap a t)) t := by
  let w := T.rate (radiusSq a)
  have hd : HasDerivAt (fun s => s * w) w t := by
    simpa using (hasDerivAt_id' t).mul_const w
  unfold turn lap
  rw [rotation_radius]
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · convert ((hd.cos.mul_const (a 0)).sub (hd.sin.mul_const (a 1))) using 1
    · rfl
    simp [rotation, w]
    ring
  · convert ((hd.sin.mul_const (a 0)).add (hd.cos.mul_const (a 1))) using 1
    · rfl
    simp [rotation, w]
    ring

theorem closed_lap (ha : radiusSq a ≤ 1) :
    ∃ P : ℝ, 0 < P ∧ Function.Periodic (fun t => T.X (T.lap a t)) P := by
  have hw := T.forward a ha
  refine ⟨2 * π / T.rate (radiusSq a), by positivity, ?_⟩
  intro t
  have e : (t + 2 * π / T.rate (radiusSq a)) * T.rate (radiusSq a) =
      t * T.rate (radiusSq a) + 2 * π := by field_simp
  simp [lap, rotation, e]

theorem projected_lap {F : Fields} (s : Star F T) (ha : radiusSq a ≤ 1) (t θ : ℝ) :
    HasDerivAt (fun τ => T.X (T.lap a τ))
      ((F.u (T.point (T.lap a t) θ) 0)⁻¹ • projected F T (T.lap a t) θ) t := by
  have hr : radiusSq (T.lap a t) ≤ 1 := by simpa [lap, rotation_radius] using ha
  have hp := s.future _ ((s.closedTube _).mpr ⟨T.lap a t, θ, hr, rfl⟩)
  have he : projected F T (T.lap a t) θ = F.u (T.point (T.lap a t) θ) 0 •
      (fderiv ℝ T.X (T.lap a t) (T.turn (T.lap a t))) := s.circulation _ hr θ
  rw [he, inv_smul_smul₀ hp.ne']
  exact ((T.smooth.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t
    (T.lap_deriv a t)
end Dust.Tube
