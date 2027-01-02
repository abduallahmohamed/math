import Ring.ArcPhysical
import Ring.Inversion

noncomputable section
open Dust.Clock Dust.Finite Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

private def accelProj : ArcPath →L[ℝ] ArcPath :=
  ContinuousLinearMap.compLeftContinuous ℝ ArcTime
    ((ContinuousLinearMap.inr ℝ XY XY).comp (ContinuousLinearMap.snd ℝ XY XY))

/-- Only the acceleration component of the orbit equation depends on the radial clock. -/
def arcScale (c : ℝ) (f : ArcPath) : ArcPath := f + (c-1) • accelProj f

lemma arcScale_apply (c : ℝ) (f : ArcPath) (s : ArcTime) :
    arcScale c f s = ((f s).1,c • (f s).2) := by
  change f s + (c-1) • ((0:XY),(f s).2) = _
  ext <;> simp <;> ring

lemma arc_scale_smooth : ContDiff ℝ ∞ (fun z : ℝ × ArcPath => arcScale z.1 z.2) :=
  contDiff_snd.add ((contDiff_fst.sub contDiff_const).smul (accelProj.contDiff.comp contDiff_snd))

private lemma arc_slice (J : ArcPath →L[ℝ] ArcPath) (G : ArcPath → ArcPath) (x : ArcData)
    (hg : ContDiffAt ℝ ∞ G x.1) :
    HasFDerivAt (fun y : ArcData => (y.1 - arcLaunch y.2 - J (G y.1),arcGate y.1))
      (arcSystem J (fderiv ℝ G x.1)) x := by
  have h1 := (ContinuousLinearMap.fst ℝ ArcPath XY).hasFDerivAt (x := x)
  have h2 := (ContinuousLinearMap.snd ℝ ArcPath XY).hasFDerivAt (x := x)
  have h3 := (hg.differentiableAt (by simp)).hasFDerivAt.comp x h1
  exact ((h1.fun_sub (arcLaunch.hasFDerivAt.comp x h2)).fun_sub
    (J.hasFDerivAt.comp x h3)).prodMk (arcGate.hasFDerivAt.comp x h1)

theorem arc_implicit (J : ArcPath →L[ℝ] ArcPath) (G : ArcPath → ArcPath)
    (r : ℝ) (p : ℝ → ArcData) (hp : Continuous p) (hg : ContDiffAt ℝ ∞ G (p r).1)
    (hgn : ∀ᶠ f in 𝓝 (p r).1, ContDiffAt ℝ ∞ G f)
    (hi : (arcSystem J (fderiv ℝ G (p r).1)).IsInvertible)
    {S : Set ℝ} (hr : r ∈ S)
    (hz : ∀ᶠ q in 𝓝[S] r, (p q).1 = arcLaunch (p q).2 +
      J (arcScale (speedSq (r,0) / speedSq (q,0)) (G (p q).1)) ∧ arcGate (p q).1 = 0) :
    ∃ ψ : ℝ → ArcData, ψ =ᶠ[𝓝[S] r] p ∧ ∀ᶠ q in 𝓝 r, ContDiffAt ℝ ∞ ψ q ∧
      (ψ q).1 = arcLaunch (ψ q).2 +
        J (arcScale (speedSq (r,0) / speedSq (q,0)) (G (ψ q).1)) ∧ arcGate (ψ q).1 = 0 := by
  let c := fun z : ℝ × ArcData => speedSq (r,0) / speedSq (z.1,0)
  let M := fun z : ℝ × ArcData =>
    (z.2.1 - arcLaunch z.2.2 - J (arcScale (c z) (G z.2.1)), arcGate z.2.1)
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have smooth (q : ℝ) (x : ArcData) (hx : ContDiffAt ℝ ∞ G x.1) :
      ContDiffAt ℝ ∞ M (q,x) := by
    have hc : ContDiffAt ℝ ∞ c (q,x) :=
      contDiffAt_const.fun_div
        (Clock.speed_smooth.comp (contDiff_fst.prodMk contDiff_const)).contDiffAt
        (clock_positive (q,0)).ne'
    have hf : ContDiffAt ℝ ∞ (fun z : ℝ × ArcData => G z.2.1) (q,x) :=
      hx.comp (f := fun z : ℝ × ArcData => z.2.1) (q,x) contDiff_snd.fst.contDiffAt
    have ha : ContDiffAt ℝ ∞ (fun z : ℝ × ArcData => arcScale (c z) (G z.2.1)) (q,x) :=
      hf.add ((hc.sub contDiffAt_const).fun_smul (accelProj.contDiff.contDiffAt.comp _ hf))
    exact ((contDiff_snd.fst.contDiffAt.sub
      (arcLaunch.contDiff.comp contDiff_snd.snd).contDiffAt).sub
      (J.contDiff.contDiffAt.comp _ ha)).prodMk (arcGate.contDiff.comp contDiff_snd.fst).contDiffAt
  have hs := smooth r (p r) hg
  have hD := (hs.differentiableAt hn).hasFDerivAt.comp (p r)
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) r (p r))
  have hd : HasFDerivAt (M ∘ fun y => (r,y)) (arcSystem J (fderiv ℝ G (p r).1)) (p r) := by
    apply (arc_slice J G (p r) hg).congr_of_eventuallyEq
    filter_upwards with y
    simp [M,c,div_self (clock_positive (r,0)).ne',arcScale]
  have inv : ((fderiv ℝ M (r,p r)).comp (ContinuousLinearMap.inr ℝ ℝ ArcData)).IsInvertible := by
    rw [hD.unique hd]
    exact hi
  have hzero : ∀ᶠ q in 𝓝[S] r, M (q,p q) = 0 := by
    filter_upwards [hz] with q h
    exact Prod.ext (sub_eq_zero.mpr (sub_eq_iff_eq_add'.mpr h.1)) h.2
  have ht : Tendsto (fun q => (q,p q)) (𝓝[S] r) (𝓝 (r,p r)) :=
    (continuous_id.prodMk hp).continuousWithinAt
  let ψ := hs.implicitFunction hn inv
  refine ⟨ψ,?_,?_⟩
  · filter_upwards [ht.eventually (hs.eventually_apply_eq_iff_implicitFunction hn inv),hzero]
      with q hu hq
    exact hu.mp (hq.trans (hzero.self_of_nhdsWithin hr).symm)
  have hψ : ContDiffAt ℝ ∞ ψ r := hs.contDiffAt_implicitFunction hn inv
  have hψr : ψ r = p r := hs.implicitFunction_apply_self hn inv
  have htψ : Tendsto ψ (𝓝 r) (𝓝 (p r)) := hψr ▸ hψ.continuousAt.tendsto
  have htM : Tendsto (fun q => (q,ψ q)) (𝓝 r) (𝓝 (r,p r)) := tendsto_id.prodMk_nhds htψ
  have hc : ContinuousAt (fun z => (fderiv ℝ M z).comp (ContinuousLinearMap.inr ℝ ℝ ArcData))
      (r,p r) := (hs.continuousAt_fderiv hn).clm_comp continuousAt_const
  have hsol : ∀ᶠ q in 𝓝 r, M (q,ψ q) = 0 :=
    (hs.eventually_apply_implicitFunction hn inv).mono fun _ h =>
      h.trans (hzero.self_of_nhdsWithin hr)
  filter_upwards [eventually_eventually_nhds.mpr hsol,
    (hψ.of_le (m := 1) (by simp)).eventually (by simp), htψ.eventually (continuousAt_fst.eventually hgn),
    htM.eventually (hc.eventually inv.eventually_nhds)] with q hq hqψ hqg hqi
  have hEq := hq.self_of_nhds
  refine ⟨?_,sub_eq_iff_eq_add'.mp (sub_eq_zero.mp (congrArg Prod.fst hEq)),congrArg Prod.snd hEq⟩
  have hqs := smooth q (ψ q) hqg
  apply (hqs.contDiffAt_implicitFunction hn hqi).congr_of_eventuallyEq
  have htq : Tendsto (fun y => (y,ψ y)) (𝓝 q) (𝓝 (q,ψ q)) :=
    tendsto_id.prodMk_nhds hqψ.continuousAt.tendsto
  filter_upwards [htq.eventually (hqs.eventually_apply_eq_iff_implicitFunction hn hqi),hq]
    with y hy h
  exact (hy.mp (h.trans hEq.symm)).symm

end Dust.Spectral
