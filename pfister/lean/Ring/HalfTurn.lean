import Ring.LapSmooth
noncomputable section
open Dust.Finite Dust.Clock Real Set
namespace Dust.Spectral
abbrev ArcTime := ↥(Icc (0:ℝ) π)
abbrev OrbitState := XY × XY
abbrev ArcPath := C(ArcTime,OrbitState)
def arcStart : ArcTime := ⟨0,left_mem_Icc.mpr pi_pos.le⟩
def arcEnd : ArcTime := ⟨π,right_mem_Icc.mpr pi_pos.le⟩
def pathExtend (f : ArcPath) (t : ℝ) := f (Set.projIcc 0 π pi_pos.le t)
def radialA (t : ℝ) (z : OrbitState) := cos t * z.1.1 + sin t * z.1.2
def radialB (t : ℝ) (z : OrbitState) := cos t * z.1.2 - sin t * z.1.1
def radialP (t : ℝ) (z : OrbitState) := cos t * z.2.1 + sin t * z.2.2 + radialB t z
def radialQ (t : ℝ) (z : OrbitState) := cos t * z.2.2 - sin t * z.2.1 + radialA t z
def vacuumODE (t : ℝ) (z : OrbitState) : OrbitState :=
  (z.2,(2 * cos t * radialA t z - z.1.1, 2 * sin t * radialA t z - z.1.2))
def gate (z : OrbitState) : XY := (z.1.2,z.2.1)
def launch (x : XY) : OrbitState := ((x.1,0),(0,x.2))
end Dust.Spectral
