import Ring.DiskSpace
import Ring.JetRestrict

noncomputable section
open Dust.Finite Set MeasureTheory
namespace Dust.Spectral
set_option maxHeartbeats 1200000
variable {r : ℝ}

abbrev DiskVector (h : 1 < r) := DiskH h × DiskH h
abbrev DiskParams (hr : 1 < r-1) := DiskVector (show 1 < r by linarith) × WeightH hr

def liftParams (hr : 1 < r-1) : DiskParams hr →L[ℝ] ForceParam :=
  let h : 1 < r := by linarith
  ((extendH h).prodMap (extendH h)).prodMap
    ((realPlane hr).subtypeL.comp (vanish hr (closedRegion (3/2))ᶜ).subtypeL)

def readVector (h : 1 < r) := (restrictH h).prodMap (restrictH h)

def vectorValue (h : 1 < r) (x : DiskVector h) (p : XY) : XY :=
  (diskValue h x.1 p,diskValue h x.2 p)

def weightValue (h : 1 < r) (w : WeightH h) (p : XY) := realAt h (xy.symm p) w.val.val

lemma lift_shape (hr : 1 < r-1) (x : DiskParams hr) :
    ShapeRep hr (vectorValue (show 1 < r by linarith) x.1) (liftParams hr x).1 := by
  intro p
  exact ⟨realPlane_rep _ x.1.1.val p,realPlane_rep _ x.1.2.val p⟩

lemma lift_weight (hr : 1 < r-1) (x : DiskParams hr) :
    Represents hr (liftParams hr x).2 (weightValue hr x.2) := realPlane_rep hr x.2.val

lemma weight_support (h : 1 < r) (w : WeightH h) :
    Function.support (weightValue h w) ⊆ closedRegion (3/2) := by
  intro p hp
  by_contra hq
  exact hp (w.property p hq)

lemma lift_norms (hr : 1 < r-1) (x : DiskParams hr) :
    ‖(liftParams hr x).1‖ = ‖x.1‖ ∧ ‖(liftParams hr x).2‖ = ‖x.2‖ := ⟨rfl,rfl⟩

def DiskForceEq (h : 1 < r) (v : DiskVector h) (u : XY → XY) (w : XY → ℝ)
    (U V : XY → Scalar) :=
  ∀ᵐ p : Plane ∂volume, xy p ∈ closedRegion 2 →
    vectorValue h v (xy p) =
      (signedField u (closedRegion (3/2)) w U (deform u (xy p)),
       signedField u (closedRegion (3/2)) w V (deform u (xy p)))

theorem read_agrees {h : 1 < r} {z : Pair} {u : XY → XY} {w : XY → ℝ}
    {U V : XY → Scalar} (hz : RealDiskAgrees h z u w U V) :
    DiskForceEq h (readVector h z) u w U V := by
  filter_upwards [hz.1] with p hp
  intro hq
  obtain ⟨hf,hg⟩ := hp hq
  change (diskValue h (restrictH h z.1) (xy p),diskValue h (restrictH h z.2) (xy p)) = _
  rw [restrict_value h hz.2.1 hq,restrict_value h hz.2.2 hq,xy.symm_apply_apply]
  exact Prod.ext (congrArg Complex.re hf) (congrArg Complex.re hg)

end Dust.Spectral
