import Ring.ArcPhysical

noncomputable section
open Dust.Finite Dust.Clock Real Set
namespace Dust.Spectral

/-- Track the physical half orbit and its two free launch coordinates as
functions of the label radius. The integral starts at zero, so every
integral representation of the path has those same coordinates. -/
theorem arc_track {u : XY → XY} (hu : ContDiff ℝ 2 u) :
    ∃ p : ℝ → ArcData, Continuous p ∧ ∀ r, (∀ s, (p r).1 s = arcOrbit u r s) ∧
      ∀ (J : ArcPath →L[ℝ] ArcPath),
        (∀ (f : ArcPath) (s : ArcTime), (J f) s = ∫ v in (0:ℝ)..s.val, pathExtend f v) →
        ∀ (g : ArcPath) (b : XY), (p r).1 = arcLaunch b + J g → b = (p r).2 := by
  have hx : ContDiff ℝ 2 (deform u) := contDiff_id.add hu
  have hv : Continuous (velocity (deform u)) :=
    (turnD_c1 hx.fst).continuous.prodMk (turnD_c1 hx.snd).continuous
  have ht : Continuous (fun z : ℝ × ArcTime => turnXY z.2.val (z.1,0)) := by
    unfold turnXY
    fun_prop
  let F : C(ℝ × ArcTime,OrbitState) :=
    ⟨fun z => arcOrbit u z.1 z.2,(hx.continuous.comp ht).prodMk (hv.comp ht)⟩
  let B := fun z : OrbitState => (z.1.1,z.2.2)
  have hb : Continuous B := continuous_fst.fst.prodMk continuous_snd.snd
  let p : ℝ → ArcData := fun r => (F.curry r,B (F (r,arcStart)))
  refine ⟨p,F.curry.continuous.prodMk (hb.comp (F.continuous.comp
    (continuous_id.prodMk continuous_const))),fun r => ⟨fun s => rfl,?_⟩⟩
  intro J hj g b he
  have hz : F (r,arcStart) = launch b + (J g) arcStart := DFunLike.congr_fun he arcStart
  rw [hj,show arcStart.val = 0 from rfl,intervalIntegral.integral_same,add_zero] at hz
  exact congrArg B hz.symm

end Dust.Spectral
