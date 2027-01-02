import Ring.Revolve

noncomputable section
open Dust.Finite (XY)
namespace Dust.Spectral

/-- Linear part of the spatial lift in the plane deformation. -/
def variation (ε : ℝ) : (XY → XY) →ₗ[ℝ] (Space → Space) where
  toFun u x :=
    let v := u (sectionAt ε x)
    let d := ε * v.1 / cylR x
    ![d * x 0, d * x 1, ε * v.2]
  map_add' := by
    intro u v
    ext x i
    fin_cases i <;> simp <;> ring
  map_smul' := by
    intro t u
    ext x i
    fin_cases i <;> simp [smul_eq_mul] <;> ring

theorem revolve_add (ε : ℝ) (F u : XY → XY) :
    revolve ε (F + u) = revolve ε F + variation ε u := by
  ext x i
  fin_cases i <;> simp [revolve,variation] <;> ring

lemma variation_vanish {ε : ℝ} {u : XY → XY} {x : Space}
    (hu : u (sectionAt ε x) = 0) : variation ε u x = 0 := by
  ext i
  fin_cases i <;> simp [variation,hu]

lemma variation_origin {ε : ℝ} {u : XY → XY}
    (hu : u (sectionAt ε 0) = 0) : variation ε u 0 = 0 :=
  variation_vanish hu

end Dust.Spectral
