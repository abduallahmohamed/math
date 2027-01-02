import Ring.VelocityPower
import Ring.ForceLevels

noncomputable section
open Dust.Finite Dust.Clock Dust.Spin Filter Topology Set
namespace Dust.Spectral
open ForceLevels
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

theorem velocity_split {a b : ℝ} (ha : 1 < a) (hb : 1 < b) (h : b ≤ a)
    (hab : a = b+1) (hb' : 3 < b) (k : ℕ) {U : XY → XY}
    (ho : MotionOrder (b+2*(k+1 : ℕ)) U) {w} (hw : LapState hb (k+1) U w)
    {B : XY → DiskVector hb} (hd : ContDiff ℝ (↑(2*k+2 : ℕ)) B)
    (he : ∀ x, rad x < 2 → ∀ᶠ p in 𝓝 0, vectorValue hb (B p) x = sectionVelocity U (x+p))
    (z : DiskVector hb)
    (hz : ∀ x, rad x < 2 → vectorValue hb z x =
      Real.sqrt (speedSq x) • vectorValue hb (graphVelocity hb w.1) x) :
    ∃ v, lap^[k+1] B 0 = z + lowerVector ha hb h v := by
  subst a
  obtain ⟨v,hv⟩ := velocity_power (k+1) (by omega) hb' ho
  refine ⟨v,vectorValue_ext ?_⟩
  have hc (u : DiskVector hb) : Continuous (vectorValue hb u) :=
    (vector_finite hb 0 (by simpa using hb) u).continuous
  apply closed_disk_eq (hc _) (hc _)
  intro x hx
  have hx' := (arc_disk (x:=x) (r:=2) (by norm_num)).mpr hx.le
  have ht : ContDiffAt ℝ (↑(2*(k+1) : ℕ)) B 0 := by rw [Nat.mul_succ]; exact hd.contDiffAt
  have hr : vectorValue hb (lap^[k+1] B 0) x = labelPair (k+1) (sectionVelocity U) x := by
    apply Prod.ext
    · exact lap_read (r := fun q => (sectionVelocity U q).1) (k+1) x
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (vectorAtPoint hb x)) ht
        ((he x hx).mono fun _ hp => congrArg Prod.fst hp)
    · exact lap_read (r := fun q => (sectionVelocity U q).2) (k+1) x
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (vectorAtPoint hb x)) ht
        ((he x hx).mono fun _ hp => congrArg Prod.snd hp)
  have hg : labelPair (k+1) U =ᶠ[𝓝 x] vectorValue hb w.1.val.1 := by
    filter_upwards [rad_cont.continuousAt.eventually (gt_mem_nhds hx)] with y hy
    exact hw.2.1 ((arc_disk (by norm_num)).mpr hy.le)
  have hh : velocity (labelPair (k+1) U) x = velocity (vectorValue hb w.1.val.1) x := by
    have hL (L : XY → ℝ) : (fun y => L (labelPair (k+1) U y)) =ᶠ[𝓝 x]
        fun y => L (vectorValue hb w.1.val.1 y) := hg.mono fun _ hq => congrArg L hq
    unfold velocity turnD
    rw [(hL Prod.fst).fderiv_eq (𝕜 := ℝ),(hL Prod.snd).fderiv_eq (𝕜 := ℝ)]
  have hadd (m n : DiskVector hb) :
      vectorValue hb (m+n) x = vectorValue hb m x + vectorValue hb n x :=
    map_add (vectorAtPoint hb x) m n
  rw [hr,hadd,hz x hx,graphVelocity_value (by linarith) w.1 x hx',← hh,
    lowerVector_value ha hb h v hx',← hv hx',add_sub_cancel]

end Dust.Spectral
#print axioms Dust.Spectral.velocity_split
