import Ring.Target
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
noncomputable section
namespace Dust
open Real
theorem rotation_radius (θ : ℝ) (a : Disk) :
    radiusSq (rotation θ a) = radiusSq a := by
  simp [radiusSq, rotation]
  nlinarith [congrArg (fun t : ℝ => t * (a 0 ^ 2 + a 1 ^ 2)) (sin_sq_add_cos_sq θ)]

variable {F : Fields} {T : Tube}
theorem Star.occupied (s : Star F T) : 0 < F.rho (T.point 0 0) :=
  (s.interior _).mpr ⟨0, 0, by norm_num [radiusSq], rfl⟩

theorem Star.off_axis (s : Star F T) {x : Space} (hx : x ∈ F.support) :
    0 < radiusSq (xy x) := by
  obtain ⟨a, θ, ha, rfl⟩ := (s.closedTube x).mp hx
  have h := T.offAxis a ha
  simp [Tube.point, cylinder, radiusSq, xy]
  nlinarith [congrArg (fun t : ℝ => t * (T.X a 0)^2) (sin_sq_add_cos_sq θ)]

theorem Tube.turn_zero_iff (T : Tube) (a : Disk) (ha : radiusSq a ≤ 1) :
    T.turn a = 0 ↔ a = 0 := by
  constructor
  · intro h
    have hv : (![-a 1, a 0] : Disk) = 0 :=
      (smul_eq_zero.mp h).resolve_left (T.forward a ha).ne'
    ext i
    fin_cases i
    · simpa using congrFun hv 1
    · simpa using congrFun hv 0
  · rintro rfl
    ext i
    fin_cases i <;> simp [Tube.turn]

def projected (F : Fields) (T : Tube) (a : Disk) (θ : ℝ) : Disk :=
  let u := F.u (T.point a θ)
  ![cos θ * u 1 + sin θ * u 2, u 3]

theorem Star.stagnation (s : Star F T) (a : Disk) (ha : radiusSq a ≤ 1) (θ : ℝ) :
    projected F T a θ = 0 ↔ a = 0 := by
  have hp := s.future _ ((s.closedTube _).mpr ⟨a, θ, ha, rfl⟩)
  have he : projected F T a θ = F.u (T.point a θ) 0 •
      (fderiv ℝ T.X a (T.turn a)) := s.circulation a ha θ
  rw [he, smul_eq_zero, or_iff_right hp.ne', ← T.turn_zero_iff a ha]
  exact (T.regular a ha).eq_iff' (map_zero _)
end Dust
