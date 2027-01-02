import Ring.ArcBlend
import Ring.ArcAccel
import Ring.ArcSobolev
noncomputable section
open Dust.Finite Dust.Clock Set Filter Topology
open scoped ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
variable {a : ℝ}

def PlanePair (h : 1 < a) (U : XY → XY) :=
  PlaneValue h (fun x => (U x).1) ∧ PlaneValue h (fun x => (U x).2)

lemma plane_pair_glue (h : 1 < a) (v : DiskVector h) {U V : XY → XY}
    (hi : ∀ x, rad x < 2 → U x = vectorValue h v x)
    (ho : ∀ x, 7/4 < rad x → U x = V x)
    (hv : ContDiff ℝ ∞ V) (hz : ∀ x, 3 < rad x → V x = 0) :
    PlanePair h U ∧ HasCompactSupport U := by
  let g := fun x => (1 - arcCut x) • V x
  have hg : ContDiff ℝ ∞ g := (contDiff_const.sub arc_cut_smooth).smul hv
  have he (x : XY) : U x = arcCut x • vectorValue h v x + g x := by
    unfold g
    by_cases hx : rad x < 2
    · by_cases hl : 7/4 < rad x
      · rw [← hi x hx,← ho x hl,← add_smul,add_sub_cancel,one_smul]
      · simp [arc_cut_one (le_of_not_gt hl),hi x hx]
    · simp [arc_cut_zero (le_of_not_gt hx),ho x (by linarith)]
  have hk (x : XY) (hx : 3 < rad x) : g x = 0 := by simp [g,hz x hx]
  refine ⟨⟨?_,?_⟩,arc_compact fun x hx => (ho x (by linarith)).trans (hz x hx)⟩
  · have H := plane_glue h v.1 arc_cut_smooth arc_cut_compact hg.fst
      (arc_compact fun x hx => congrArg Prod.fst (hk x hx))
    simp_rw [he]
    exact H
  · have H := plane_glue h v.2 arc_cut_smooth arc_cut_compact hg.snd
      (arc_compact fun x hx => congrArg Prod.snd (hk x hx))
    simp_rw [he]
    exact H

def arcSecond (U : XY → XY) (x : XY) := turnAccel (deform U) x + x

lemma arc_second_eq {U V : XY → XY} {x : XY} (he : U =ᶠ[𝓝 x] V) :
    arcSecond U x = arcSecond V x := by
  have h : deform U =ᶠ[𝓝 x] deform V := by
    filter_upwards [he] with y hy
    rw [deform,deform,hy]
  rw [arcSecond,arcSecond,arc_accel_eq h]

def ExtendedMotion (h : 1 < a) (u U : XY → XY) :=
  EqOn U u (closedRegion 2) ∧ ContDiff ℝ 4 U ∧
  (∀ x, 7/4 < rad x → ContDiffAt ℝ ∞ U x) ∧
  (PlanePair h U ∧ HasCompactSupport U) ∧
  PlanePair h (arcSecond U) ∧ HasCompactSupport (arcSecond U)

theorem extend_motion (h : 1 < a) (ha : 1 < a-4) (z : motionGraph h)
    {Y : XY → XY} (hy : ContDiff ℝ ∞ Y)
    (he : EqOn Y (deform (vectorValue h z.val.1)) outerDisk) :
    ∃ U, ExtendedMotion h (vectorValue h z.val.1) U := by
  let u := vectorValue h z.val.1
  let U := arcBlend u Y
  have hu : ContDiff ℝ 4 u := vector_finite h 4 (by norm_num; exact ha) _
  obtain ⟨hf,hg⟩ := arc_blend_regular he hy hu
  refine ⟨U,arc_blend_disk he,hf,hg,?_,?_⟩
  · exact plane_pair_glue h z.val.1 (fun _ hx => (arc_blend_inner u Y hx).eq_of_nhds)
      (fun _ hx => (arc_blend_outer he hx).eq_of_nhds)
      (arc_outside_smooth hy) (fun _ hx => arc_outside_zero Y hx)
  · have hv : ContDiff ℝ ∞ (arcSecond (arcOutside Y)) :=
      (arc_accel_smooth (contDiff_id.add (arc_outside_smooth hy))).add contDiff_id
    apply plane_pair_glue h z.val.2 _ (fun _ hx => arc_second_eq (arc_blend_outer he hx)) hv
    · intro x hx
      have hi : deform (arcOutside Y) =ᶠ[𝓝 x] id := by
        filter_upwards [rad_cont.continuousAt.eventually (lt_mem_nhds hx)] with y hy'
        rw [deform,arc_outside_zero Y hy',add_zero,id_eq]
      rw [arcSecond,arc_accel_eq hi,arc_accel_id,neg_add_cancel]
    · intro x hx
      rw [arc_second_eq (arc_blend_inner u Y hx),arcSecond]
      have htg : turnAccel (deform u) x = vectorValue h z.val.2 x - x :=
        graph_turnD (a:=a) (by linarith) z x ((arc_disk (by norm_num)).mpr hx.le)
      rw [htg,sub_add_cancel]
end Dust.Spectral
