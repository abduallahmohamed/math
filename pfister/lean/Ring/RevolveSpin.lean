import Ring.Revolve
import Ring.Target
import Ring.Motion

noncomputable section
open Dust.Finite Real
namespace Dust.Spectral

lemma cylR_spin (θ : ℝ) (x : Space) : cylR (spin θ x) = cylR x :=
  congrArg Real.sqrt (rotation_radius θ (xy x))

lemma sectionAt_spin (ε θ : ℝ) (x : Space) :
    sectionAt ε (spin θ x) = sectionAt ε x := by
  unfold sectionAt
  rw [cylR_spin]
  rfl

theorem revolve_spin (ε : ℝ) (F : XY → XY) (θ : ℝ) (x : Space) :
    revolve ε F (spin θ x) = spin θ (revolve ε F x) := by
  unfold revolve
  rw [sectionAt_spin,cylR_spin]
  ext i
  fin_cases i <;> simp [spin, rotation, xy] <;> ring

lemma cylR_cylinder {r : ℝ} (hr : 0 ≤ r) (z θ : ℝ) :
    cylR (cylinder ![r,z] θ) = r := by
  simp [cylR,cylinder]
  rw [mul_pow,mul_pow,← mul_add,cos_sq_add_sin_sq,mul_one,sqrt_sq hr]

lemma sectionAt_cylinder {ε : ℝ} (he : 0 < ε) (p : XY)
    (hr : 0 < 1 + ε * p.1) (θ : ℝ) :
    sectionAt ε (cylinder ![1 + ε * p.1, ε * p.2] θ) = p := by
  unfold sectionAt
  rw [cylR_cylinder hr.le]
  simp [cylinder,he.ne']

theorem revolve_cylinder {ε : ℝ} (he : 0 < ε) (F : XY → XY) (p : XY)
    (hr : 0 < 1 + ε * p.1) (θ : ℝ) :
    revolve ε F (cylinder ![1 + ε * p.1, ε * p.2] θ) =
      cylinder ![1 + ε * (F p).1, ε * (F p).2] θ := by
  unfold revolve
  rw [sectionAt_cylinder he p hr,cylR_cylinder hr.le]
  ext i
  fin_cases i <;> simp [cylinder,← mul_assoc,hr.ne']

end Dust.Spectral
