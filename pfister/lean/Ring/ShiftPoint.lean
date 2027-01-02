import Ring.ShiftJet
noncomputable section
open Dust.Finite Dust.Clock MeasureTheory Set Filter Topology
namespace Dust.Spectral
variable {a : ℝ} {n : ℕ}
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

theorem shift_point {h : 1 < a} {e : ThinIndex} {u f : XY → XY} {v : XY} {w : XY → ℝ}
    {t : ℝ} {Y : DiskVector h} (hb : NewtonBalance e.val u t)
    (ha : rad v ≤ 1/2)
    (hp : ∀ x ∈ closedRegion 2, x+v ∈ closedRegion 2 → deform f x = deform u (x+v))
    (hw : ∀ x, w x = density (x+v))
    (hf : DiskForceEq h Y f w (radialPart e.val 1 0) (radialPart e.val 0 1)) :
    ∀ x ∈ interior (closedRegion 2), x+v ∈ interior (closedRegion 2) →
      vectorValue h Y x = ringField e.val u (x+v) := by
  obtain ⟨k,hc⟩ := hb.1
  let T := fun p => Finite.xy p + v
  have ht : Continuous T := Finite.xy.continuous.add continuous_const
  let S := Finite.xy ⁻¹' interior (closedRegion 2) ∩ T ⁻¹' interior (closedRegion 2)
  have hs : IsOpen S := (isOpen_interior.preimage Finite.xy.continuous).inter
    (isOpen_interior.preimage ht)
  have he : (vectorValue h Y ∘ Finite.xy) =ᵐ[volume.restrict S] (ringField e.val u ∘ T) := by
    apply (ae_restrict_iff' hs.measurableSet).mpr
    filter_upwards [hf] with p hh
    intro hm
    have hx : Finite.xy p ∈ closedRegion 2 := interior_subset hm.1
    have hy : T p ∈ closedRegion 2 := interior_subset hm.2
    have hs' (y : XY) (hz : density (y+v) ≠ 0) :=
      hp y (small_source_disk (density_shift_support ha hz)) (small_source_disk (density_support hz))
    refine (hh hx).trans ?_
    change weightedRingField e.val f w (Finite.xy p) = _
    rw [funext hw,ringField_shift ha hs' (hp _ hx hy)]
    rfl
  have heq := Measure.eqOn_of_ae_eq he (vector_cont h Y).continuousOn
    ((ringField_cont hc e.property).comp ht.continuousOn
      (show MapsTo T S (closedRegion 2) from fun _ h => interior_subset h.2))
    (by rw [hs.interior_eq]; exact subset_closure)
  intro x hx hy
  obtain ⟨p,rfl⟩ := Finite.xy.surjective x
  exact heq (x := p) ⟨hx,hy⟩

theorem ShiftJet.pointwise {b : 1 < a-1} {hn : a ≤ 2*n} {e : ThinIndex} {k : ℕ} {U : XY → XY} :
    let h : 1 < a := by linarith
    ∀ {z : motionGraph h × ℝ}, ShiftJet b hn e k U z → RegularRoot b hn e z →
    ∃ Z : XY → DiskInput b, ContDiff ℝ k Z ∧
      diskArgs b (Z 0) = (positionPart h z,diskDensity b) ∧
      ContDiffAt ℝ k (restrictedRing b hn (referenceCap b) e ∘ Z) 0 ∧
      (∀ v : XY, rad v ≤ 1/2 → ∀ x ∈ closedRegion 2,
        deform (vectorValue h (diskArgs b (Z v)).1) x = deform U (x+v)) ∧
      ∀ x ∈ interior (closedRegion 2), ∀ᶠ v in 𝓝 (0 : XY),
        vectorValue h (diskResult h (restrictedRing b hn (referenceCap b) e (Z v))) x =
          ringField e.val (vectorValue h (positionPart h z)) (x+v) := by
  intro h z hj hr
  obtain ⟨Z,hZ,h0,hf,hu,hv⟩ := hj
  refine ⟨Z,hZ,h0,hf,hu,?_⟩
  intro x hx
  have ht : Tendsto (fun v : XY => x+v) (𝓝 0) (𝓝 x) := by
    have ht : Continuous (fun v : XY => x+v) := continuous_const.add continuous_id
    simpa only [add_zero] using ht.tendsto 0
  have ha : rad (0:XY) < 1/2 := by norm_num [rad]
  filter_upwards [hv,ht (isOpen_interior.mem_nhds hx),
    rad_cont.continuousAt.eventually (gt_mem_nhds ha)] with v hh hxx ha'
  exact shift_point (e:=e) hr.2.1 (le_of_lt ha') hh.1 hh.2.1 hh.2.2.2 x hx hxx
end Dust.Spectral
