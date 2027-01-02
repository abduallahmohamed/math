import Ring.ArcEstimate
import Ring.ArcLift
import Ring.ArcPhysical
noncomputable section
open Dust.Finite Dust.Clock Set Filter Topology
namespace Dust.Spectral
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

lemma arc_derivative_cont {e t : ℝ} {u : XY → XY}
    (hb : NewtonBalance e u t) (he : e ∈ Ioc (0:ℝ) (1/24))
    (r : CollarRadius) : Continuous (fun s : ArcTime => arcDerivative e t u (r,s)) := by
  obtain ⟨_,hc⟩ := hb.1
  have hx : Continuous (fun s : ArcTime => deform u (arcLabel (r,s))) :=
    hc.forward.continuous.comp (arc_label_cont.comp (continuous_const.prodMk continuous_id))
  apply continuous_iff_continuousAt.mpr
  intro s
  have h := collarAccel_smooth hc he (arc_label_mem (r,s)).1 (arc_label_mem (r,s)).2 t r
  exact (h.continuousAt_fderiv (by simp)).comp (x := s) (f := fun q => deform u (arcLabel (r,q))) hx.continuousAt

def ArcRegular (J : ArcPath →L[ℝ] ArcPath) (e t : ℝ) (u : XY → XY) :=
  ∀ r : CollarRadius, ∃ f g : ArcPath, ∃ b : XY, ∃ M : ArcPath →L[ℝ] ArcPath,
    (∀ s, f s = arcOrbit u r s) ∧ (∀ s, g s = arcRhs e t r u (f s)) ∧
    f = arcLaunch b + J g ∧ arcGate f = 0 ∧
    (∀ (v : ArcPath) s, M v s = ((v s).2,arcDerivative e t u (r,s) (v s).1)) ∧
    (arcSystem J M).IsInvertible

theorem arc_branch :
    let h : 1 < ((6:ℕ):ℝ) := by norm_num
    let b : 1 < ((6:ℕ):ℝ)-1 := by norm_num
    ∃ J : ArcPath →L[ℝ] ArcPath,
      (∀ (f : ArcPath) (s : ArcTime), (J f) s = ∫ v in (0:ℝ)..s.val, pathExtend f v) ∧
      ∀ U ∈ 𝓝 (0 : motionGraph h × ℝ), ∀ᶠ e in 𝓝[>] (0:ℝ),
        ∃ he : e ∈ Ioc (0:ℝ) (1/24), ∃ z ∈ U,
          RegularRoot (n:=3) b (by norm_num) ⟨e,he⟩ z ∧
          ArcRegular J e z.2 (vectorValue h (positionPart h z)) := by
  intro h b
  obtain ⟨J,hj,δ,hd,hs⟩ := arc_lift_stable
  refine ⟨J,hj,?_⟩
  intro U hU
  have ha := arc_estimate h (by norm_num) hd
  filter_upwards [point_branch _ (inter_mem hU ha)] with e hroot
  obtain ⟨he,z,⟨hz,hb⟩,hw,_⟩ := hroot
  refine ⟨he,z,hz,hw,?_⟩
  intro r
  have hm : Reflection h (positionPart h z) := z.1.property.1
  have hn := hw.2.1
  obtain ⟨f,g,x,hf,hg,hx,hy⟩ := hn.arc_physical hj he
    (vector_finite h 2 (by norm_num) _) hm (arc_radius r)
  obtain ⟨M,hM,hi⟩ := hs _ (arc_derivative_cont hn he r) (fun s => hb e he hn (r,s))
  exact ⟨f,g,x,M,hf,hg,hx,hy,hM,hi⟩
end Dust.Spectral
