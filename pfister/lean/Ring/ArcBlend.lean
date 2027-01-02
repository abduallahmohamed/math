import Ring.ArcCartesian
noncomputable section
open Dust.Finite Dust.Clock Set Filter Topology Real
open scoped ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 900000

lemma arc_sq (x : XY) : rad x ^ 2 = x.1^2 + x.2^2 := Real.sq_sqrt (by positivity)
lemma arc_disk {x : XY} {r : ℝ} (hr : 0 ≤ r) : x ∈ closedRegion r ↔ rad x ≤ r := by
  exact ⟨fun h => Real.sqrt_le_iff.mpr ⟨hr,h⟩,fun h => (Real.sqrt_le_iff.mp h).2⟩

lemma arc_compact {E : Type} [Zero E] {f : XY → E}
    (h : ∀ x, 3 < rad x → f x = 0) : HasCompactSupport f := by
  apply HasCompactSupport.of_support_subset_isCompact (compact_closedRegion 3)
  intro x hx
  rw [arc_disk (by norm_num)]
  exact le_of_not_gt fun hg => hx (h x hg)

def arcCut (x : XY) := smoothTransition (4 * (4 - (x.1^2+x.2^2)))

lemma arc_cut_smooth : ContDiff ℝ ∞ arcCut := by
  exact smoothTransition.contDiff.comp
    (f := fun x : XY => 4 * (4 - (x.1^2+x.2^2))) (by fun_prop)

lemma arc_cut_zero {x : XY} (h : 2 ≤ rad x) : arcCut x = 0 := by
  apply smoothTransition.zero_of_nonpos
  nlinarith [arc_sq x]

lemma arc_cut_one {x : XY} (h : rad x ≤ 7/4) : arcCut x = 1 := by
  apply smoothTransition.one_of_one_le
  have hn : 0 ≤ rad x := Real.sqrt_nonneg _
  nlinarith [arc_sq x]

lemma arc_cut_compact : HasCompactSupport arcCut :=
  arc_compact fun _ h => arc_cut_zero (by linarith)

def arcOutside (Y : XY → XY) (x : XY) := diskCutoff x • (Y x - x)
def arcBlend (u Y : XY → XY) (x : XY) := if rad x < 2 then u x else arcOutside Y x

lemma arc_outside_zero (Y : XY → XY) {x : XY} (hx : 3 < rad x) : arcOutside Y x = 0 := by
  unfold arcOutside
  rw [diskCutoff_zero (by nlinarith [arc_sq x] : 9 ≤ x.1^2+x.2^2),zero_smul]

lemma arc_outside_smooth {Y : XY → XY} (hy : ContDiff ℝ ∞ Y) :
    ContDiff ℝ ∞ (arcOutside Y) := diskCutoff_smooth.smul (hy.sub contDiff_id)

variable {u Y : XY → XY}

lemma arc_outside_eq (h : EqOn Y (deform u) outerDisk) {x : XY}
    (hl : 7/4 ≤ rad x) (hr : rad x ≤ 2) : arcOutside Y x = u x := by
  have hd : diskCutoff x = 1 := diskCutoff_one (by
    have hm := (arc_disk (x:=x) (r:=2) (by norm_num)).mpr hr
    change x.1^2+x.2^2 ≤ (2:ℝ)^2 at hm
    linarith)
  rw [arcOutside,hd,h (show x ∈ outerDisk from ⟨hl,hr⟩),deform,one_smul,add_sub_cancel_left]

lemma arc_blend_disk (h : EqOn Y (deform u) outerDisk) :
    EqOn (arcBlend u Y) u (closedRegion 2) := by
  intro x hx
  unfold arcBlend
  split
  · rfl
  · exact arc_outside_eq h (by linarith) ((arc_disk (by norm_num)).mp hx)

lemma arc_blend_inner (u Y : XY → XY) {x : XY} (hx : rad x < 2) :
    arcBlend u Y =ᶠ[𝓝 x] u := by
  filter_upwards [rad_cont.continuousAt.eventually (gt_mem_nhds hx)] with y hy
  exact ite_eq_left hy

lemma arc_blend_outer (h : EqOn Y (deform u) outerDisk) {x : XY} (hx : 7/4 < rad x) :
    arcBlend u Y =ᶠ[𝓝 x] arcOutside Y := by
  filter_upwards [rad_cont.continuousAt.eventually (lt_mem_nhds hx)] with y hy
  unfold arcBlend
  split
  · exact (arc_outside_eq h hy.le (le_of_lt (by assumption))).symm
  · rfl

lemma arc_blend_regular (h : EqOn Y (deform u) outerDisk) (hy : ContDiff ℝ ∞ Y)
    {n : ℕ} (hu : ContDiff ℝ n u) :
    ContDiff ℝ n (arcBlend u Y) ∧ ∀ x, 7/4 < rad x → ContDiffAt ℝ ∞ (arcBlend u Y) x := by
  have he (x : XY) (hx : 7/4 < rad x) : ContDiffAt ℝ ∞ (arcBlend u Y) x :=
    (arc_outside_smooth hy).contDiffAt.congr_of_eventuallyEq (arc_blend_outer h hx)
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,he⟩
  intro x
  by_cases hx : rad x < 2
  · exact hu.contDiffAt.congr_of_eventuallyEq (arc_blend_inner u Y hx)
  · exact (he x (by linarith)).of_le (by simp)
end Dust.Spectral
