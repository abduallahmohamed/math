import Ring.LabelGain
noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral
variable {s t : ℝ} {f : XY → ℝ}
set_option maxHeartbeats 1200000

lemma label_lap_compact (k : ℕ) (hf : HasCompactSupport f) :
    HasCompactSupport (labelLap^[k] f) := by
  have hd {g : XY → ℝ} (v : XY) (hg : HasCompactSupport g) : HasCompactSupport (labelDir v g) :=
    (hg.fderiv ℝ).comp_left (g := fun L : XY →L[ℝ] ℝ => L v) rfl
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (hd (1,0) (hd (1,0) ih)).add (hd (0,1) (hd (0,1) ih))

lemma label_lap_smooth_at (k : ℕ) {x : XY} (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (labelLap^[k] f) x := by
  have hd {g : XY → ℝ} (v : XY) (hg : ContDiffAt ℝ ∞ g x) :
      ContDiffAt ℝ ∞ (labelDir v g) x :=
    (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (hd (1,0) (hd (1,0) ih)).add (hd (0,1) (hd (0,1) ih))

lemma disk_collar_glue (ht : 1 < t) (v : DiskH ht)
    (he : ∀ x, rad x < 2 → f x = diskValue ht v x)
    (hs : ∀ x, 7/4 < rad x → ContDiffAt ℝ ∞ f x)
    (hc : HasCompactSupport f) : PlaneValue ht f := by
  let g := fun x => (1 - arcCut x) * f x
  have hg : ContDiff ℝ ∞ g := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : 7/4 < rad x
    · exact (contDiffAt_const.sub arc_cut_smooth.contDiffAt).mul (hs x hx)
    · have hh : rad x < 15/8 := by linarith
      apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [rad_cont.continuousAt.eventually (gt_mem_nhds hh)] with y hy
      have hy' : 0 ≤ rad y := Real.sqrt_nonneg _
      have ha : arcCut y = 1 := by
        apply Real.smoothTransition.one_of_one_le
        nlinarith [arc_sq y]
      simp [g,ha]
  have hk : HasCompactSupport g := hc.mul_left (f := fun x => 1 - arcCut x)
  have heq : f = fun x => arcCut x * diskValue ht v x + g x := by
    funext x
    unfold g
    by_cases hx : rad x < 2
    · rw [he x hx]
      ring
    · simp [arc_cut_zero (le_of_not_gt hx)]
  rw [heq]
  exact plane_glue ht v arc_cut_smooth arc_cut_compact hg hk

theorem disk_lap_gain (k : ℕ) {hs : 1 < s} {ht : 1 < t}
    (hl : 1 < s-2*k) (hf : ContDiff ℝ (↑(2*k : ℕ)) f) (hp : PlaneValue hs f)
    (ho : ∀ x, 7/4 < rad x → ContDiffAt ℝ ∞ f x) (hc : HasCompactSupport f)
    (v : DiskH ht) (he : ∀ x, rad x < 2 → (labelLap^[k] f) x = diskValue ht v x) :
    PlaneValue (show 1 < t+2*k by linarith [(Nat.cast_nonneg (α:=ℝ) k)]) f :=
  plane_lap_gain k hl hf hp (disk_collar_glue ht v he
    (fun x hx => label_lap_smooth_at k (ho x hx)) (label_lap_compact k hc))
end Dust.Spectral
