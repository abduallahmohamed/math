import Ring.SmoothTrim
noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 1400000

theorem inverse_infty {X Y : XY → XY} (hx : ContDiff ℝ ∞ X)
    (hl : Function.LeftInverse Y X) (hr : Function.RightInverse Y X)
    (hd : ∀ p v, fderiv ℝ X p v = 0 → v = 0) : ContDiff ℝ ∞ Y := by
  rw [contDiff_iff_contDiffAt]
  intro q
  obtain ⟨p,rfl⟩ := hr.surjective q
  have hi : Function.Injective (fderiv ℝ X p).toLinearMap := by
    intro v w h
    apply sub_eq_zero.mp
    apply hd p
    rw [map_sub,sub_eq_zero]
    exact h
  let e : XY ≃L[ℝ] XY :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ X p).toLinearMap hi).toContinuousLinearEquiv
  have h : HasFDerivAt X (e : XY →L[ℝ] XY) p := (hx.differentiable (by simp) p).hasFDerivAt
  have hc : ContDiffAt ℝ ∞ X p := hx.contDiffAt
  apply (hc.to_localInverse h (by simp)).congr_of_eventuallyEq
  exact (hc.hasStrictFDerivAt h (by simp)).localInverse_unique (Eventually.of_forall hl)

structure BaselineChart (W : XY → XY) : Prop where
  smooth : ContDiff ℝ ∞ W
  compact : HasCompactSupport W
  outside : ∀ p, 3 < rad p → W p = 0
  small : LocalChart W (1/2) (closedRegion (3/2))
  inverse : ContDiff ℝ ∞ (undo W)

lemma make_baseline {W : XY → XY} (hw : ContDiff ℝ ∞ W) (hs : HasCompactSupport W)
    (ho : ∀ p, 3 < rad p → W p = 0)
    (hb : ∀ p, ‖W p‖ ≤ 1/2 ∧ ‖fderiv ℝ W p‖ ≤ 1/2) : BaselineChart W := by
  have hc : SmallChange W (1/2) :=
    ⟨hw.of_le (by simp),by norm_num,fun p => by simpa using (hb p).2⟩
  refine ⟨hw,hs,ho,⟨hc,fun p _ => (hb p).1,?_⟩,?_⟩
  · intro p hp
    change p.1^2+p.2^2 ≤ (3/2:ℝ)^2 at hp
    linarith
  · apply inverse_infty (contDiff_id.add hw) hc.left hc.right
    intro p
    have hd := (hc.positive p).ne'
    exact LinearMap.ker_eq_bot'.mp (by_contra fun hn => hd (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hn))

theorem baseline_branch :
    let h : 1 < ((6:ℕ):ℝ) := by norm_num
    let b : 1 < ((6:ℕ):ℝ)-1 := by norm_num
    ∀ u ∈ 𝓝 (0 : motionGraph h × ℝ), ∀ᶠ e in 𝓝[>] (0:ℝ),
      ∃ he : e ∈ Ioc (0:ℝ) (1/24), ∃ z ∈ u,
        SmoothRoot (n:=3) b (by norm_num) ⟨e,he⟩ z ∧
        ∃ U W, ExtendedMotion h (vectorValue h (positionPart h z)) U ∧
          NewtonSmooth e z.2 U ∧ BaselineChart W ∧ EqOn W U (closedRegion 2) := by
  intro h b u hu
  obtain ⟨η,hη,ht⟩ := smooth_trim b (by norm_num : (0:ℝ) < 1/2)
  have hs : ∀ᶠ z in 𝓝 0, ‖positionPart h z‖ < η :=
    (positionPart h).continuous.continuousAt.norm.eventually
      (gt_mem_nhds (by rwa [map_zero,norm_zero] : ‖positionPart h 0‖ < η))
  filter_upwards [smooth_newtonian _ (inter_mem hu hs)] with e he
  obtain ⟨hi,z,⟨hz,hz'⟩,hr,U,hU,hn⟩ := he
  obtain ⟨W,hw,hc,hv,ho,hb⟩ := ht _ hz' U hn.1 hU.1
  exact ⟨hi,z,hz,hr,U,W,hU,hn,make_baseline hw hc ho hb,hv⟩
end Dust.Spectral
