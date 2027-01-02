import Ring.TraceCylinder

noncomputable section
open Dust.Finite Dust.Clock
open scoped ContDiff
namespace Dust.Spectral.Spatial

def avgPoint (ε : ℝ) (Y : XY → XY) (p : XY × ℝ) : Space :=
  spin p.2 (atMeridian ε Y p.1)

def avgRegion := {p : XY × ℝ | rad p.1 < 3 ∧ |p.2| < 1}

variable {ε : ℝ} {Y : XY → XY}

theorem avgPoint_smooth (ε : ℝ) {Y : XY → XY} (hy : BaselineChart Y) :
    ContDiff ℝ ∞ (avgPoint ε Y) := by
  have hd : ContDiff ℝ ∞ (deform Y) := contDiff_id.add hy.smooth
  rw [contDiff_pi]
  intro i
  fin_cases i <;> simp [avgPoint,spin,rotation,xy,atMeridian] <;> fun_prop

theorem avgPoint_label (he : ε ∈ Set.Ioc (0:ℝ) (1/24)) (hy : BaselineChart Y)
    (p : XY × ℝ) (hp : p ∈ avgRegion) : tubeLabel ε Y (avgPoint ε Y p) = p.1 := by
  rw [tubeLabel,avgPoint,revolve_spin,sectionAt_spin]
  exact meridian_label hy he (meridian_positive hy he hp.1.le)

theorem avgPoint_inj (he : ε ∈ Set.Ioc (0:ℝ) (1/24)) (hy : BaselineChart Y) :
    Set.InjOn (avgPoint ε Y) avgRegion := by
  have hangle (p : XY × ℝ) (hp : p ∈ avgRegion) :
      p.2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    obtain ⟨hl,hu⟩ := abs_lt.mp hp.2
    constructor <;> linarith [Real.two_le_pi]
  intro p hp q hq h
  have hlabel : p.1 = q.1 :=
    (avgPoint_label he hy p hp).symm.trans
      ((congrArg (tubeLabel ε Y) h).trans (avgPoint_label he hy q hq))
  refine Prod.ext hlabel (Real.injOn_sin (hangle p hp) (hangle q hq) ?_)
  have hsin := congrFun h 1
  simp only [avgPoint,hlabel] at hsin
  apply mul_right_cancel₀ (meridian_positive hy he hq.1.le).ne'
  simpa [spin,rotation,xy,atMeridian] using hsin

end Dust.Spectral.Spatial
