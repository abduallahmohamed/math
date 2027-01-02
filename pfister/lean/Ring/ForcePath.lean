import Ring.ShapeWitness

open Dust.Finite Dust.Clock Filter Topology Set MeasureTheory
namespace Dust.Spectral
variable {b : ℝ}
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

/-- On the interior shared by two translated disks, the almost everywhere
force identity holds pointwise by continuity of the original ring field. -/
lemma force_overlap (bb : 1 < b-1) {e : ThinIndex} {u : XY → XY} {k : NNReal}
    (hc : LocalChart u k (closedRegion (3/2))) {v : XY} (hv : rad v ≤ 1/2)
    (z : DiskInput bb) :
    let h : 1 < b := by linarith
    let f := vectorValue h (diskArgs bb z).1
    let w := weightValue bb (diskArgs bb z).2
    ∀ V : DiskVector h,
    (∀ x ∈ closedRegion 2, x+v ∈ closedRegion 2 → deform f x = deform u (x+v)) →
    (∀ x, w x = density (x+v)) →
    DiskForceEq h V f w (radialPart e.val 1 0) (radialPart e.val 0 1) →
    ∀ x, rad x < 2 → rad (x+v) < 2 → vectorValue h V x = weightedRingField e.val f w x := by
  intro h f w V hu hw hf
  let S := {x : XY | rad x < 2} ∩ {x | rad (x+v) < 2}
  have hs : IsOpen S := (isOpen_lt rad_cont continuous_const).inter
    (isOpen_lt (rad_cont.comp (continuous_id.add continuous_const)) continuous_const)
  have hm {x : XY} (hx : x ∈ S) : x ∈ closedRegion 2 ∧ x+v ∈ closedRegion 2 :=
    ⟨(arc_disk (by norm_num)).mpr hx.1.le,(arc_disk (by norm_num)).mpr hx.2.le⟩
  have hsrc (y : XY) (hy : density (y+v) ≠ 0) :=
    hu y (small_source_disk (density_shift_support hv hy)) (small_source_disk (density_support hy))
  have hg : ContinuousOn (weightedRingField e.val f w) S := by
    apply ContinuousOn.congr (f := fun x => ringField e.val u (x+v))
      ((ringField_cont hc e.property).comp (continuous_id.add continuous_const).continuousOn
        (fun _ hx => (hm hx).2))
    intro x hx
    rw [funext hw]
    exact ringField_shift hv hsrc (hu x (hm hx).1 (hm hx).2) _
  have hi : MeasurePreserving Finite.xy.symm volume volume :=
    MeasurePreserving.symm Finite.xy.toHomeomorph.toMeasurableEquiv xy_volume
  have he : vectorValue h V =ᵐ[volume.restrict S] weightedRingField e.val f w := by
    apply (ae_restrict_iff' hs.measurableSet).mpr
    filter_upwards [hi.quasiMeasurePreserving.ae hf] with x hx
    simp only [Finite.xy.apply_symm_apply] at hx
    exact fun hS => hx (hm hS).1
  have hV : Continuous (vectorValue h V) := (shape_c1 (lift_shape bb (V,diskDensity bb))).continuous
  exact fun x hx hy => Measure.eqOn_of_ae_eq he hV.continuousOn hg
    (by rw [hs.interior_eq]; exact subset_closure) (show x ∈ S from ⟨hx,hy⟩)

theorem force_path (bb : 1 < b-1) {e : ThinIndex} {t : ℝ} {u U : XY → XY} {k : NNReal}
    (hc : LocalChart u k (closedRegion (3/2))) (he : EqOn U u (closedRegion 2))
    (Y : XY → DiskInput bb) :
    let hb : 1 < b := by linarith
    ∀ G : DiskInput bb → DiskOutput hb,
    (∀ᶠ v in 𝓝 (0 : XY),
      (∀ x ∈ closedRegion 2, x+v ∈ closedRegion 2 →
        deform (vectorValue hb (diskArgs bb (Y v)).1) x = deform u (x+v)) ∧
      (∀ x, weightValue bb (diskArgs bb (Y v)).2 x = density (x+v)) ∧
      ShiftBalance bb e.val t u v (Y v) ∧
      DiskForceEq hb (diskResult hb (G (Y v))) (vectorValue hb (diskArgs bb (Y v)).1)
        (weightValue bb (diskArgs bb (Y v)).2) (radialPart e.val 1 0) (radialPart e.val 0 1)) →
    ∀ x, rad x < 2 → ∀ᶠ v in 𝓝 (0 : XY),
      vectorValue hb (diskResult hb (G (Y v))) x =
        (t / (1+e.val*(deform U (x+v)).1)^3,0) -
          speedSq (x+v) • (arcSecond U (x+v) - (x+v)) := by
  intro hb G ht x hx
  have hm {p : XY} (hp : rad p < 2) := (arc_disk (x:=p) (r:=2) (by norm_num)).mpr hp.le
  have hrad : Continuous (fun v => rad (x+v)) := rad_cont.comp (continuous_const.add continuous_id)
  filter_upwards [ht,rad_cont.continuousAt.eventually
    (gt_mem_nhds (show rad 0 < 1/2 by simp [rad])),
    hrad.continuousAt.eventually (gt_mem_nhds (show rad (x+0) < 2 by simpa using hx))]
    with v hv hs hy
  obtain ⟨hu,hw,ha,hf⟩ := hv
  have hg := force_overlap bb (e:=e) hc hs.le (Y v) _ hu hw hf x hx hy
  have heq : U =ᶠ[𝓝 (x+v)] u := by
    filter_upwards [rad_cont.continuousAt.eventually (gt_mem_nhds hy)] with y h
    exact he (hm h)
  have hdef : deform U (x+v) = deform u (x+v) := by rw [deform,deform,he (hm hy)]
  rw [hg,hdef,arc_second_eq heq,arcSecond,add_sub_cancel_right,← hu x (hm hx) (hm hy)]
  exact eq_sub_of_add_eq' (ha x (hm hx) (hm hy))

end Dust.Spectral
