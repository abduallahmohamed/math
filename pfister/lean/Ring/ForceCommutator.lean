import Ring.SpeedPower
import Ring.LapInduction

noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set
namespace Dust.Spectral
variable {a b : ℝ} {U G : XY → XY}
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

private lemma dir_neg_near {x : XY} {f g : XY → ℝ} (v : XY)
    (he : f =ᶠ[𝓝 x] -g) : labelDir v f =ᶠ[𝓝 x] -(labelDir v g) := by
  filter_upwards [he.eventuallyEq_nhds] with y hy
  simp only [labelDir,hy.fderiv_eq (𝕜 := ℝ),fderiv_neg,neg_apply,Pi.neg_apply]

private lemma lap_neg_near {x : XY} {f g : XY → ℝ} (k : ℕ)
    (he : f =ᶠ[𝓝 x] -g) : labelLap^[k] f =ᶠ[𝓝 x] -(labelLap^[k] g) := by
  induction k with
  | zero => exact he
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    have h (v : XY) := dir_neg_near v (dir_neg_near v ih)
    filter_upwards [h (1,0),h (0,1)] with y hy hz
    simp only [labelLap,hy,hz,Pi.neg_apply,neg_add]

lemma labelPair_neg_near {x : XY} (k : ℕ) (he : G =ᶠ[𝓝 x] -U) :
    labelPair k G x = -labelPair k U x := by
  exact Prod.ext (lap_neg_near (g := fun p => (U p).1) (f := fun p => (G p).1) k
    (he.mono fun _ h => congrArg Prod.fst h)).eq_of_nhds
    (lap_neg_near (g := fun p => (U p).2) (f := fun p => (G p).2) k
    (he.mono fun _ h => congrArg Prod.snd h)).eq_of_nhds

/-- The force part of the linearized equation is the full vector output
minus the known clock acceleration. Only interior labels enter the estimate. -/
def ForceCommutator (ha : 1 < a) (hb : 1 < b)
    (D : (motionGraph hb × ℝ) →L[ℝ] (DiskOutput hb × ℝ)) (U G : XY → XY) : Prop :=
  ∀ k : ℕ, 1 ≤ k → MotionOrder (b+2*k) U → ∀ w, LapState hb k U w →
    ∃ W : DiskVector ha, ∀ x, rad x < 2 →
      labelPair k G x - vectorValue hb (diskResult hb (D w).1 - clockTimes hb w.1.val.2) x =
        vectorValue ha W x

/-- At a root the speed and force commutators sum to the negative of the
linearized vector output. The speed estimate is independent of the force. -/
theorem lap_output_of_force_commutator {ha : 1 < a} {hb : 1 < b} (l : b ≤ a)
    (hab : a = b+1) (hb' : 3 < b)
    {D : (motionGraph hb × ℝ) →L[ℝ] (DiskOutput hb × ℝ)}
    (hroot : ∀ x, rad x < 2 → speedSq x • (arcSecond U x - x) + G x = 0)
    (hcomm : ForceCommutator ha hb D U G) : LapOutput ha hb l D U := by
  subst a
  intro k hk horder w hw
  obtain ⟨W,hW⟩ := hcomm k hk horder w hw
  obtain ⟨_,_,hf⟩ := horder
  obtain ⟨V,hV⟩ := speed_power k hk hb' hf
  refine ⟨-(V+W),?_⟩
  have bb : 1 < b-1 := by linarith
  have hc (v : DiskVector hb) : Continuous (vectorValue hb v) :=
    (shape_c1 (lift_shape bb (v,diskDensity bb))).continuous
  apply vectorValue_ext
  apply closed_disk_eq (hc _) (hc _)
  intro x hx
  have hd := (arc_disk (x:=x) (r:=2) (by norm_num)).mpr hx.le
  let A := fun q => speedSq q • (arcSecond U q - q)
  have he : G =ᶠ[𝓝 x] -A := by
    filter_upwards [rad_cont.continuousAt.eventually (gt_mem_nhds hx)] with q hq
    exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hroot q hq)
  have hc' := hW x hx
  rw [labelPair_neg_near k he] at hc'
  have hv : ∀ v w : DiskVector hb, vectorValue hb (v-w) x =
      vectorValue hb v x - vectorValue hb w x := fun v w => map_sub (vectorAtPoint hb x) v w
  rw [hv,clockTimes_apply hb _ hd,← hw.2.2 hd] at hc'
  rw [lowerVector_value ha hb l _ hd]
  change vectorAtPoint ha x (-(V+W)) = _
  rw [map_neg,map_add]
  change -(vectorValue ha V x + vectorValue ha W x) = _
  rw [← hV hd,← hc']
  unfold A
  have cancel (p q r : XY) : -((p-q) + (-p - (r-q))) = r := by abel
  exact cancel _ _ _

end Dust.Spectral
#print axioms Dust.Spectral.lap_output_of_force_commutator
