import Ring.ArcJoint
import Ring.ArcStable
noncomputable section
open Dust.Finite Dust.Clock Set Filter Topology Real
open scoped ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
variable {u : XY → XY} {F : ℝ → OrbitState → OrbitState}

structure OrbitEquation (u : XY → XY) (F : ℝ → OrbitState → OrbitState) : Prop where
  regular : ContDiff ℝ 2 u
  mirror : ∀ x ∈ closedRegion 2, u (x.1,-x.2) = ((u x).1,-(u x).2)
  deriv : ∀ (r : CollarRadius) (s : ℝ),
    HasDerivAt (fullState u r.val) (F r.val (fullState u r.val s)) s
  smooth : ∀ (r : CollarRadius) (s : ℝ),
    ∀ᶠ p in 𝓝 (r.val,fullState u r.val s), ContDiffAt ℝ ∞ (Function.uncurry F) p

def OrbitBound (δ : ℝ) (u : XY → XY) (F : ℝ → OrbitState → OrbitState) : Prop :=
  ∀ (r : CollarRadius) (s : ArcTime) (v : OrbitState),
    ‖fderiv ℝ (F r.val) (fullState u r.val s.val) v - vacuumODE s.val v‖ ≤ δ * ‖v‖

theorem OrbitEquation.domain (h : OrbitEquation u F) :
    ∃ U, IsOpen U ∧ ContDiffOn ℝ ∞ (Function.uncurry F) U ∧
      ∀ (r : CollarRadius) (s : ℝ), (r.val,fullState u r.val s) ∈ U := by
  let S := {p | ContDiffAt ℝ ∞ (Function.uncurry F) p}
  refine ⟨interior S,isOpen_interior,fun p hp => ?_,fun r s => mem_interior_iff_mem_nhds.mpr (h.smooth r s)⟩
  exact (show ContDiffAt ℝ ∞ (Function.uncurry F) p from interior_subset hp).contDiffWithinAt

theorem OrbitEquation.integral (h : OrbitEquation u F) {J : ArcPath →L[ℝ] ArcPath}
    (hj : ∀ (f : ArcPath) (s : ArcTime), (J f) s = ∫ v in (0:ℝ)..s.val, pathExtend f v)
    (r : CollarRadius) :
    ∃ f g : ArcPath, ∃ b : XY, (∀ s, f s = arcOrbit u r.val s) ∧
      (∀ s, g s = F r.val (f s)) ∧ f = arcLaunch b + J g ∧ arcGate f = 0 := by
  have hu := h.regular
  have hm := h.mirror
  have hr := arc_radius r
  let X := deform u
  have hx : ContDiff ℝ 2 X := contDiff_id.add hu
  have hr' : r.val ∈ Ioc (0:ℝ) 2 := ⟨by linarith [hr.1],hr.2⟩
  have hd (s : ℝ) : HasDerivAt (fun v => X (turnXY v (r,0))) (velocity X (turnXY s (r,0))) s :=
    (turnD_lap (hx.fst.of_le (by norm_num)) r s).prodMk (turnD_lap (hx.snd.of_le (by norm_num)) r s)
  have hg := arc_gates hu hm hr'
  change gate (X (turnXY 0 (r,0)),_root_.deriv (fun v => X (turnXY v (r,0))) 0) = 0 ∧
    gate (X (turnXY π (r,0)),_root_.deriv (fun v => X (turnXY v (r,0))) π) = 0 at hg
  rw [(hd 0).deriv,(hd π).deriv] at hg
  refine integral_arc hj (h.deriv r) ?_ hg.1 hg.2
  intro s
  exact (h.smooth r s).self_of_nhds.continuousAt.comp (x := fullState u r.val s)
    (f := fun z => (r.val,z)) (continuousAt_const.prodMk continuousAt_id)

end Dust.Spectral
