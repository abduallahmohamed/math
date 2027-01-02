import Ring.InteriorBranch
noncomputable section
open Dust.Finite Dust.Clock Dust.Spin Filter Topology Set MeasureTheory
open scoped ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

lemma disk_accel_eq {U u : XY → XY} (hU : ContDiff ℝ 2 U) (hu : ContDiff ℝ 2 u)
    (he : EqOn U u (closedRegion 2)) :
    EqOn (turnAccel (deform U)) (turnAccel (deform u)) (closedRegion 2) := by
  have hc {f : XY → XY} (hf : ContDiff ℝ 2 f) : Continuous (turnAccel (deform f)) := by
    have h : ContDiff ℝ 2 (deform f) := contDiff_id.add hf
    exact (second_turn_cont h.fst).prodMk (second_turn_cont h.snd)
  apply closed_disk_eq (hc hU) (hc hu)
  intro x hx
  apply arc_accel_eq
  filter_upwards [rad_cont.continuousAt.eventually (gt_mem_nhds hx)] with y hy
  exact congrArg (y + ·) (he ((arc_disk (by norm_num)).mpr (le_of_lt hy)))

lemma disk_ring_eq {U u : XY → XY} (he : EqOn U u (closedRegion 2)) (e : ℝ) :
    EqOn (ringField e U) (ringField e u) (closedRegion 2) := by
  have hd (x : XY) (hx : x ∈ closedRegion 2) : deform U x = deform u (x+0) := by
    rw [add_zero,deform,deform,he hx]
  intro x hx
  have ht := ringField_shift (a:=0) (by norm_num [rad])
    (fun y hy => hd y (small_source_disk (density_shift_support (by norm_num [rad]) hy))) (hd x hx) e
  simpa only [add_zero,weightedRingField,ringField] using ht

def NewtonSmooth (e t : ℝ) (U : XY → XY) : Prop :=
  ContDiff ℝ ∞ U ∧ ContDiff ℝ ∞ (arcSecond U) ∧ HasCompactSupport U ∧
  0 < t ∧ PointBalance e U t ∧
  (∫ x in {x : XY | x.1^2+x.2^2 < 4}, density x * (deform U x).1) = 0 ∧
  (∀ x ∈ closedRegion 2, U (x.1,-x.2) = ((U x).1,-(U x).2)) ∧
  (∀ x ∈ closedRegion 2, 1/2 ≤ 1+e*(deform U x).1)

theorem newton_of_extension {a : ℝ} {n : ℕ} (ba : 1 < a-1) (ha' : 1 < a-2)
    (hn' : a ≤ 2*n) {e : ℝ} (hi : e ∈ Ioc (0:ℝ) (1/24)) :
    let h : 1 < a := by linarith
    ∀ z, SmoothRoot ba hn' ⟨e,hi⟩ z → ∀ U, ContDiff ℝ ∞ U → HasCompactSupport U →
      EqOn U (vectorValue h (positionPart h z)) (closedRegion 2) → NewtonSmooth e z.2 U := by
  intro h z ha U hs hc hU
  have ht : ContDiff ℝ ∞ (arcSecond U) :=
    (arc_accel_smooth (contDiff_id.add hs)).add contDiff_id
  have hn := ha.1.2.1
  have hv : ContDiff ℝ 2 (vectorValue h (positionPart h z)) := by
    simpa using vector_finite h 2 (by norm_num; exact ha') (positionPart h z)
  have hp := hn.everywhere hi hv
  have hd (x : XY) (hx : x ∈ closedRegion 2) :
      deform U x = deform (vectorValue h (positionPart h z)) x := congrArg (x + ·) (hU hx)
  refine ⟨hs,ht,hc,ha.1.2.2.1,?_,?_,?_,?_⟩
  · intro x hx
    rw [disk_accel_eq (hs.of_le (by simp)) hv hU hx,disk_ring_eq hU e hx,hd x hx]
    exact hp x hx
  · refine Eq.trans (setIntegral_congr_fun (by measurability) ?_) hn.2.1
    intro x hx
    have hh : x ∈ closedRegion 2 := by
      change x.1^2+x.2^2 < 4 at hx
      change x.1^2+x.2^2 ≤ (2:ℝ)^2
      linarith
    simp only [hd x hh]
  · intro x hx
    have hh : (x.1,-x.2) ∈ closedRegion 2 := by simpa [closedRegion] using hx
    rw [hU hx,hU hh]
    exact z.1.property.1 x hx
  · intro x hx
    obtain ⟨_,hc⟩ := hn.1
    rw [hd x hx]
    exact chart_radius hc hi hx

theorem smooth_newtonian :
    let h : 1 < ((6:ℕ):ℝ) := by norm_num
    let b : 1 < ((6:ℕ):ℝ)-1 := by norm_num
    ∀ u ∈ 𝓝 (0 : motionGraph h × ℝ), ∀ᶠ e in 𝓝[>] (0:ℝ),
      ∃ he : e ∈ Ioc (0:ℝ) (1/24), ∃ z ∈ u,
        SmoothRoot (n:=3) b (by norm_num) ⟨e,he⟩ z ∧
        ∃ U, ExtendedMotion h (vectorValue h (positionPart h z)) U ∧ NewtonSmooth e z.2 U := by
  intro h b u hu
  filter_upwards [interior_branch u hu] with e he
  obtain ⟨hi,z,hz,ha,_,_,_,_,_,_,_,_,_,_,_,_,U,hU,_,hs,_⟩ := he
  exact ⟨hi,z,hz,ha,U,hU,newton_of_extension (n:=3) b (by norm_num) (by norm_num)
    hi z ha U hs hU.2.2.2.1.2 hU.1⟩
end Dust.Spectral
