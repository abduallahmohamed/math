import Ring.ShiftShape
import Ring.ShiftForce
import Ring.ShiftDensity
noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral
variable {a : ℝ}
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

lemma small_source_disk {x : XY} (hx : x ∈ closedRegion (3/2)) :
    x ∈ closedRegion 2 := by
  change x.1^2+x.2^2 ≤ (3/2:ℝ)^2 at hx
  change x.1^2+x.2^2 ≤ (2:ℝ)^2
  linarith

def ShiftBalance (b : 1 < a-1) (e t : ℝ) (u : XY → XY)
    (v : XY) (z : DiskInput b) : Prop :=
  let h : 1 < a := by linarith
  let f := vectorValue h (diskArgs b z).1
  let w := weightValue b (diskArgs b z).2
  ∀ x ∈ closedRegion 2, x+v ∈ closedRegion 2 →
    speedSq (x+v) • turnAccel (deform u) (x+v) + weightedRingField e f w x =
      (t / (1+e*(deform f x).1)^3,0)

theorem shift_balance {r : ℝ} (b : 1 < a-1) (hr : 1 < r) (k : ℕ) (hl : a+k ≤ r) {e t : ℝ} {U : XY → XY} :
    let h : 1 < a := by linarith
    ∀ u : DiskVector h, PointBalance e (vectorValue h u) t →
      PlanePair hr U → EqOn U (vectorValue h u) (closedRegion 2) →
      ∃ Z : XY → DiskInput b, ContDiff ℝ k Z ∧ diskArgs b (Z 0) = (u,diskDensity b) ∧
        ∀ v : XY, rad v ≤ 1/2 →
          (∀ x ∈ closedRegion 2, deform (vectorValue h (diskArgs b (Z v)).1) x =
            deform U (x+v)) ∧
          (∀ x, weightValue b (diskArgs b (Z v)).2 x = density (x+v)) ∧
          ShiftBalance b e t (vectorValue h u) v (Z v) := by
  intro h u hb hu he
  obtain ⟨V,hV,h0,hv⟩ := shift_shape_orders h hr k hl hu u he
  let W := fun v => shiftDensity b (Finite.xy.symm v)
  let Z : XY → DiskInput b := fun v => (V v,W v)
  have hc : ContDiff ℝ k Z := hV.prodMk (((shiftDensity_smooth b).of_le (show (k : WithTop ℕ∞) ≤ ∞ by simp)).comp Finite.xy.symm.contDiff)
  refine ⟨Z,hc,Prod.ext h0 ?_,?_⟩
  · change W 0 = _
    simp [W]
  intro v ha
  have hd (x : XY) : weightValue b (W v) x = density (x+v) := by
    have hh : ‖Finite.xy.symm v‖ ≤ 1/2 := by
      rw [← xy_rad_eq_norm,ContinuousLinearEquiv.apply_symm_apply]
      exact ha
    simpa [W] using shiftDensity_apply b hh x
  refine ⟨hv v,hd,?_⟩
  intro x hx hxv
  have hp (y : XY) (hy : y ∈ closedRegion 2) (hyv : y+v ∈ closedRegion 2) :
      deform (vectorValue h (V v)) y = deform (vectorValue h u) (y+v) := by
    rw [hv v y hy,deform,deform,he hyv]
  have hs (y : XY) (hy : density (y+v) ≠ 0) :=
    hp y (small_source_disk (density_shift_support ha hy)) (small_source_disk (density_support hy))
  change _ + weightedRingField e (vectorValue h (V v)) (weightValue b (W v)) x =
    (t / (1+e*(deform (vectorValue h (V v)) x).1)^3,0)
  rw [funext hd,ringField_shift ha hs (hp x hx hxv),hp x hx hxv]
  exact hb _ hxv
end Dust.Spectral
