import Ring.PatchPhysical
import Ring.TubeCut
import Ring.TubeCoordinates
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 280000

open Filter Topology
variable {s : ℝ}

variable {r : ℝ} {hs : 3/2 < s} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E}

open Dust.Finite Dust.Clock Dust.RelMotion

def maskedVelocity (c R : ℝ) (v : Dust.Vec) (p : Space) : Dust.Vec :=
  let a := c * (v 1 / R)
  let b := c * (v 2 / R)
  ![c * v 0,p 0 * a - p 1 * b,p 1 * a + p 0 * b,c * v 3]

theorem masked_patch {C R : E → Space → ℝ} {V : E → Space → Dust.Vec}
    {P : E → Space → Space} (hc : LocalPatch hs 0 r x C)
    (hr : LocalPatch hs 0 r x (fun y p => (R y p)⁻¹))
    (hv : ∀ i, LocalPatch hs 0 r x (fun y p => V y p i))
    (hp : ∀ i, LocalPatch hs 0 r x (fun y p => P y p i)) (i : Index) :
    LocalPatch hs 0 r x (fun y p => maskedVelocity (C y p) (R y p) (V y p) (P y p) i) := by
  have ha := hc.mul ((hv 1).quot hr)
  have hb := hc.mul ((hv 2).quot hr)
  fin_cases i <;> simp [maskedVelocity]
  · exact hc.mul (hv 0)
  · exact ((hp 0).mul ha).sub ((hp 1).mul hb)
  · exact ((hp 1).mul ha).add ((hp 0).mul hb)
  · exact hc.mul (hv 3)

theorem tube_label_bound {ε : ℝ} {Y : XY → XY} (he : ε ∈ Set.Ioc (0:ℝ) (1/24))
    (hy : BaselineChart Y) {p : Space} (hp : rad (tubeLabel ε Y p) ≤ 2) : radial p ≤ 4 := by
  have ho (a : XY) (ha : 3 < rad a) : undo Y a = a := by
    have hf : deform Y a = a := by simp [deform,hy.outside a ha]
    simpa only [hf] using hy.small.left a
  apply le_of_lt
  apply fixedBox_radial_lt
  by_contra h
  unfold tubeLabel at hp
  rw [revolve_outside he ho h] at hp
  exact h (section_box he (by linarith))

theorem masked_eq {ε R : ℝ} {W : XY → XY} {v : XY → Dust.Vec}
    {z p : Space} {a : XY} {w : Dust.Vec} (ha : undo W (sectionAt ε z) = a)
    (h : rad a ≤ 2 → R = radiusAt ε W a ∧ w = v a ∧ p = z) :
    maskedVelocity (velocityCut a) R w p = extendVelocity ε W v z := by
  by_cases ht : rad a ≤ 2
  · obtain ⟨rfl,rfl,rfl⟩ := h ht
    simp [maskedVelocity,extendVelocity,cutLabel,ha]
  have hz : velocityCut a = 0 := by
    apply velocityCut_zero
    by_contra! hh
    exact ht (Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩)
  simp [maskedVelocity,extendVelocity,cutLabel,ha,hz]

end Dust.Spectral.Spatial
