import Ring.LabelForce
import Ring.LabelClockRate
import Ring.MotionFamily
noncomputable section
open Dust.Finite Dust.Clock MeasureTheory Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 430000
variable {s ε : ℝ} {Y : XY → XY}

variable {r t : ℝ} {hs : 3/2 < s-1} {ht : 3/2 < t-1}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {u : E → Motion hs} {W : E → XY → XY} {δ τ : E → ℝ}
  {a : SourceArray hs r}
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 4096

theorem SolvedTube.regular_family {φ : E → SourceArray hs 8} {k : 1 < s}
    (h : SolvedTube hs 8 ε x W δ τ u φ)
    (hn : ∃ n : ℕ, s = n) (he : ε ∈ Ioc (0:ℝ) (1/24))
    (hd : ContDiffAt ℝ ∞ δ x) (h0 : δ x = 0)
    (hl : ContDiffAt ℝ ∞ (fun y => Real.sqrt (τ y / ε)) x)
    (hx : DiskFamily k x (fun y p => (deform (W y) p).1))
    (hv : DiskFamily k x (fun y p => (sectionVelocity (W y) p).1) ∧
          DiskFamily k x (fun y p => (sectionVelocity (W y) p).2))
    (ha : DiskFamily k x (fun y p => (speedSq p • turnAccel (deform (W y)) p).1) ∧
          DiskFamily k x (fun y p => (speedSq p • turnAccel (deform (W y)) p).2)) :
    let U := fun y => physicalBranch hs 8 (u y) (φ y)
    DiskFamily k x (fun y p => (regularMotion (δ y) ε (τ y) (W y) (U y) p).1) ∧
    DiskFamily k x (fun y p => (regularMotion (δ y) ε (τ y) (W y) (U y) p).2) := by
  intro U
  have hr : (4:ℝ) ≤ 8 := by norm_num
  have b : 3/2 < s := by linarith
  have hy := h.baseline
  have hc (c : ℝ) := label_fixed b hr he hy x (contDiff_const (c := c))
  let R := fun y => radiusAt ε (W y)
  let V := fun y => sectionVelocity (W y)
  let H := fun y => onRing ε (W y) (U y)
  have hR : LabelPatch b 8 x ε (W x) R :=
    (hc 1).add ((hc ε).mul (hx.patch b hr hn he hy))
  have hC : ContDiff ℝ ∞ (R x) := by
    have hX : ContDiff ℝ ∞ (deform (W x)) := contDiff_id.add hy.smooth
    exact contDiff_const.add (contDiff_const.mul hX.fst)
  have h1 := hv.1.patch b hr hn he hy
  have h2 := hv.2.patch b hr hn he hy
  obtain ⟨hb,hI⟩ := label_clock_rate (V := V) (H := H) hr he hy hd hl h0 hR hC
    (fun _ h => meridian_positive hy he h) h1 h2 (fun i j => (h.value i j).patch b hr hn he hy)
  obtain ⟨f,g⟩ := label_force (U := U) (I := fun y p => (RelMotion.perturbed (δ y) (H y p))⁻¹)
    (P := fun y => atMeridian ε (W y)) (V := V) hr hd hR hb h1 h2 hI
    (fun a i j => (h.jet a i j).patch b hr hn he hy)
  exact ⟨((ha.1.patch b hr hn he hy).add f).disk (by norm_num) hn he hy,
    ((ha.2.patch b hr hn he hy).add g).disk (by norm_num) hn he hy⟩

end Dust.Spectral.Spatial
