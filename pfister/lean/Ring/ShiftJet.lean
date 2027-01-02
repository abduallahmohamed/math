import Ring.ShiftBalance
noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set MeasureTheory
open scoped ContDiff
namespace Dust.Spectral
variable {a : ℝ} {n : ℕ}
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

def ShiftJet (b : 1 < a-1) (hn : a ≤ 2*n) (e : ThinIndex) (k : ℕ) (U : XY → XY) :
    let h : 1 < a := by linarith
    (motionGraph h × ℝ) → Prop :=
  let h : 1 < a := by linarith
  let F := restrictedRing b hn (referenceCap b) e
  fun z => ∃ Z : XY → DiskInput b, ContDiff ℝ k Z ∧
    diskArgs b (Z 0) = (positionPart h z,diskDensity b) ∧
    ContDiffAt ℝ k (F ∘ Z) 0 ∧
    (∀ v : XY, rad v ≤ 1/2 → ∀ x ∈ closedRegion 2,
      deform (vectorValue h (diskArgs b (Z v)).1) x = deform U (x+v)) ∧
    ∀ᶠ v in 𝓝 (0 : XY),
      (∀ x ∈ closedRegion 2, x+v ∈ closedRegion 2 →
        deform (vectorValue h (diskArgs b (Z v)).1) x = deform (vectorValue h (positionPart h z)) (x+v)) ∧
      (∀ x, weightValue b (diskArgs b (Z v)).2 x = density (x+v)) ∧
      ShiftBalance b e.val z.2 (vectorValue h (positionPart h z)) v (Z v) ∧
      DiskForceEq h (diskResult h (F (Z v))) (vectorValue h (diskArgs b (Z v)).1)
        (weightValue b (diskArgs b (Z v)).2) (radialPart e.val 1 0) (radialPart e.val 0 1)

theorem shift_jet_near (ha : 1 < a-2) (hn : a ≤ 2*n) :
    let h : 1 < a := by linarith
    let b : 1 < a-1 := by linarith
    ∃ W ∈ 𝓝 (0 : motionGraph h × ℝ), ∀ᶠ e in 𝓝[>] (0:ℝ),
      ∀ he : e ∈ Ioc (0:ℝ) (1/24), ∀ z ∈ W, RegularRoot b hn ⟨e,he⟩ z →
        ∀ (r : ℝ) (hr : 1 < r) (k : ℕ), a+k ≤ r →
          ∀ U, PlanePair hr U → EqOn U (vectorValue h (positionPart h z)) (closedRegion 2) →
            ShiftJet b hn ⟨e,he⟩ k U z := by
  intro h b
  obtain ⟨s,hs,hd⟩ := reference_near b hn
  obtain ⟨η,hη,hc⟩ := smooth_restriction b hn (referenceCap b)
  let L := (changeShape b).comp (positionPart h)
  let T := fun z => referenceInput b + L z
  have ht : ContDiff ℝ ∞ T := contDiff_const.add L.contDiff
  have hp := (liftP b).continuous.comp ht.continuous
  have h1 : ‖(liftP b (T 0)).1‖ < η := by
    simp only [T,map_zero,add_zero]
    exact reference_zero b hη
  have h2 : ‖(liftP b (T 0)).2‖ < referenceCap b := by
    simp only [T,map_zero,add_zero]
    exact reference_cap b
  have hs0 : s ∈ 𝓝 (T 0) := by simpa [T] using hs
  refine ⟨_,inter_mem (ht.continuous.continuousAt.preimage_mem_nhds (interior_mem_nhds.mpr hs0)) (inter_mem ((hp.fst.norm.tendsto 0).eventually (gt_mem_nhds h1))
    ((hp.snd.norm.tendsto 0).eventually (gt_mem_nhds h2))),?_⟩
  filter_upwards [hc,hd] with e he hd'
  intro hi z hz hrz r hr k hk U hu hu'
  obtain ⟨Z,hZ,h0,hv⟩ := shift_balance b hr k hk (positionPart h z)
    (RegularRoot.point ha hn ⟨e,hi⟩ z hrz) hu hu'
  have hz0 : Z 0 = T z := by
    change diskArgs b (Z 0) = diskArgs b (T z)
    rw [h0]
    exact Prod.ext (zero_add _).symm (add_zero _).symm
  have hf := (he hi (T z) hz.2.1 hz.2.2).1
  rw [← hz0] at hf
  refine ⟨Z,hZ,h0,(hf.of_le (show (k : WithTop ℕ∞) ≤ ∞ by simp)).comp 0 hZ.contDiffAt,fun v hv' => (hv v hv').1,?_⟩
  have hs' : s ∈ 𝓝 (Z 0) := by rw [hz0]; exact mem_interior_iff_mem_nhds.mp hz.1
  have ha0 : rad (0:XY) < 1/2 := by norm_num [rad]
  filter_upwards [hZ.continuous.continuousAt.preimage_mem_nhds hs',
    rad_cont.continuousAt.eventually (gt_mem_nhds ha0)] with v hvs hva
  obtain ⟨hx,hw,hb⟩ := hv v (le_of_lt hva)
  refine ⟨?_,hw,hb,(hd' hi (Z v) hvs).2.2⟩
  intro x hxx hxv
  rw [hx x hxx,deform,deform,hu' hxv]
end Dust.Spectral
