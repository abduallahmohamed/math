import Ring.SliceSmooth
import Ring.WeakTesting
import Ring.BandEval

open Dust.Finite Set Filter Topology
open scoped ContDiff
noncomputable section
namespace Dust.Spectral
namespace SliceRegular
variable {f : XY × XY → ℝ} {n : ℕ} {t : ℝ} (h : SliceRegular f)

def step (f : XY × XY → ℝ) (v : XY) (p : XY × XY) :=
  fderiv ℝ f p (0,v)

include h in
lemma next (v : XY) : SliceRegular (step f v) where
  smooth := by
    intro p hp
    exact ((h.smooth p hp).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  zero := by
    intro x y hx
    have hc : Continuous (fun p : XY × XY => p.1.1^2+p.1.2^2) := by fun_prop
    have hz : f =ᶠ[𝓝 (x,y)] (fun _ => (0:ℝ)) := by
      filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hx)] with z hz
      exact h.zero _ _ hz
    simp [step,hz.fderiv_eq (𝕜 := ℝ)]

def lift (h : SliceRegular f) (hn : t ≤ 2*n) (y : XY) :=
  bandCoordinate hn (h.test y)

lemma lift_cont (hn : t ≤ 2*n) : ContinuousOn (h.lift hn) sourceOpen :=
  fun _ hy => ((bandCoordinate_continuous hn).continuousAt.comp (h.test_cont hy)).continuousWithinAt

lemma eval (ht : 1 < t) (hn : t ≤ 2*n) {y : XY} (hy : y ∈ sourceOpen) (x : Plane) :
    bandEval ht x (h.lift hn y) = (↑(f (xy x,y)) : ℂ) := by
  rw [bandEval_apply,lift,bandCoordinate_apply ht,h.test_eq hy]
  rfl

def row (l : XY →L[ℝ] ℝ) := ContinuousLinearMap.smulRightL ℝ ℝ ℝ XY Coeff l

def slope (h : SliceRegular f) (hn : t ≤ 2*n) (y : XY) :=
  row (ContinuousLinearMap.fst ℝ ℝ ℝ) ((h.next (1,0)).lift hn y) +
  row (ContinuousLinearMap.snd ℝ ℝ ℝ) ((h.next (0,1)).lift hn y)

lemma lift_deriv (ht : 1 < t) (hn : t ≤ 2*n) {y : XY} (hy : y ∈ sourceOpen) :
    HasFDerivAt (h.lift hn) (h.slope hn y) y := by
  refine testing_deriv (bandEval ht) (bandEval_sep ht) source_open ?_ ?_ hy
  · exact ((row _).continuous.comp_continuousOn ((h.next (1,0)).lift_cont hn)).add
      ((row _).continuous.comp_continuousOn ((h.next (0,1)).lift_cont hn))
  intro x z hz
  have eq : bandEval ht x ∘ h.lift hn =ᶠ[𝓝 z] fun w => (↑(f (xy x,w)) : ℂ) :=
    (source_open.eventually_mem hz).mono fun _ hw => h.eval ht hn hw x
  have hd := ((h.smooth (xy x,z) hz).differentiableAt (by simp)).hasFDerivAt
  have hi : HasFDerivAt (fun w : XY => (xy x,w)) (ContinuousLinearMap.inr ℝ XY XY) z :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have hc := Complex.ofRealCLM.hasFDerivAt.comp z (hd.comp z hi)
  apply HasFDerivAt.congr_of_eventuallyEq _ eq
  have hc' : (bandEval ht x).comp (h.slope hn z) =
      Complex.ofRealCLM.comp ((fderiv ℝ f (xy x,z)).comp (ContinuousLinearMap.inr ℝ XY XY)) := by
    apply ContinuousLinearMap.ext
    intro v
    change bandEval ht x (v.1 • (h.next (1,0)).lift hn z + v.2 • (h.next (0,1)).lift hn z) =
      Complex.ofRealCLM (fderiv ℝ f (xy x,z) (0,v))
    have hv : ((0,v) : XY × XY) = v.1 • ((0,(1,0)) : XY × XY) +
        v.2 • ((0,(0,1)) : XY × XY) := by ext <;> simp
    rw [map_add,map_smul,map_smul,(h.next _).eval ht hn hz,(h.next _).eval ht hn hz,hv,
      map_add,map_smul,map_smul,map_add,map_smul,map_smul]
    rfl
  rw [hc']
  exact hc

theorem lift_smooth (ht : 1 < t) (hn : t ≤ 2*n) :
    ContDiffOn ℝ ∞ (h.lift hn) sourceOpen := by
  apply contDiffOn_infty.mpr
  intro m
  induction m generalizing f with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact h.lift_cont hn
  | succ m ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen source_open]
    refine ⟨fun _ hy => (h.lift_deriv ht hn hy).differentiableAt.differentiableWithinAt,
      fun h => by simp at h, ?_⟩
    have hd : ContDiffOn ℝ m (h.slope hn) sourceOpen :=
      ((row _).contDiff.comp_contDiffOn (ih (h.next (1,0)))).add
        ((row _).contDiff.comp_contDiffOn (ih (h.next (0,1))))
    exact hd.congr fun _ hy => (h.lift_deriv ht hn hy).fderiv

end SliceRegular

theorem regular_profile {U : XY → Scalar} (h : GoodProfile U) : SliceRegular (profile U) := by
  refine ⟨fun p hp => h p (show p.2.1^2+p.2.2^2 ≤ (2:ℝ)^2 from by
    norm_num; exact le_of_lt hp),?_⟩
  intro x y hx
  simp [profile,masked,bandMask,Real.smoothTransition.zero_of_nonpos
    (by linarith : 9-(x.1^2+x.2^2) ≤ 0)]

end Dust.Spectral
