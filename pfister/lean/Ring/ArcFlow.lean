import Ring.ArcRadial

noncomputable section
open Filter Topology
open scoped ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

private def arcConst : OrbitState →L[ℝ] ArcPath where
  toFun := ContinuousMap.const ArcTime
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by fun_prop

/-- A smooth implicit branch on an open neighborhood, for a parameter
slice where the equation reduces to fixing the initial datum. -/
private theorem smooth_branch {P B : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {F : P × B → B} {p : P} {b : B}
    (hs : ∀ᶠ z in 𝓝 (p,b), ContDiffAt ℝ ∞ F z)
    (slice : ∀ᶠ y in 𝓝 b, F (p,y) = y - b) :
    ∃ ψ : P → B, (∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ ψ q) ∧
      ∀ᶠ z in 𝓝 (p,b), (F z = 0 ↔ ψ z.1 = z.2) := by
  have h := hs.self_of_nhds
  obtain ⟨ψ,hp,hψ,hsol,hunique⟩ := Inversion.field_branch h slice
  refine ⟨ψ,?_,hunique⟩
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hd := (h.differentiableAt hn).hasFDerivAt.comp b
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) p b)
  have hD : HasFDerivAt (F ∘ fun y => (p,y)) (ContinuousLinearMap.id ℝ B) b :=
    ((hasFDerivAt_id (𝕜 := ℝ) b).sub_const b).congr_of_eventuallyEq slice
  have hi : ((fderiv ℝ F (p,b)).comp (ContinuousLinearMap.inr ℝ P B)).IsInvertible :=
    ⟨ContinuousLinearEquiv.refl ℝ B,hD.unique hd⟩
  have hc : ContinuousAt (fun z => (fderiv ℝ F z).comp (ContinuousLinearMap.inr ℝ P B))
      (p,b) := (h.continuousAt_fderiv hn).clm_comp continuousAt_const
  have ht : Tendsto ψ (𝓝 p) (𝓝 b) := hp ▸ hψ.continuousAt.tendsto
  have hg : Tendsto (fun q => (q,ψ q)) (𝓝 p) (𝓝 (p,b)) := tendsto_id.prodMk_nhds ht
  filter_upwards [eventually_eventually_nhds.mpr hsol,
    (hψ.of_le (m := 1) (by simp)).eventually (by simp), hg.eventually hs,
    hg.eventually (hc.eventually hi.eventually_nhds)] with q hq hqψ hqs hqi
  apply (hqs.contDiffAt_implicitFunction hn hqi).congr_of_eventuallyEq
  have htq : Tendsto (fun y => (y,ψ y)) (𝓝 q) (𝓝 (q,ψ q)) :=
    tendsto_id.prodMk_nhds hqψ.continuousAt.tendsto
  filter_upwards [htq.eventually (hqs.eventually_apply_eq_iff_implicitFunction hn hqi),hq]
    with y hy hy0
  exact (hy.mp (hy0.trans hq.self_of_nhds.symm)).symm

/-- Local rescaled integral curves depend smoothly on radius and elapsed time. -/
theorem arc_flow (J : ArcPath →L[ℝ] ArcPath) (G : ℝ → ArcPath → ArcPath)
    (X : ℝ → OrbitState) (r : ℝ) (hx : ∀ᶠ q in 𝓝 r, ContDiffAt ℝ ∞ X q)
    (hg : ∀ᶠ z in 𝓝 (r,ContinuousMap.const ArcTime (X r)),
      ContDiffAt ℝ ∞ (Function.uncurry G) z) :
    ∃ ψ : ℝ × ℝ → ArcPath, (∀ᶠ p in 𝓝 (r,(0:ℝ)), ContDiffAt ℝ ∞ ψ p) ∧
      ∀ᶠ z in 𝓝 ((r,(0:ℝ)),ContinuousMap.const ArcTime (X r)),
        (z.2 = ContinuousMap.const ArcTime (X z.1.1) + z.1.2 • J (G z.1.1 z.2) ↔ ψ z.1 = z.2) := by
  let F := fun z : (ℝ × ℝ) × ArcPath =>
    z.2 - (arcConst (X z.1.1) + z.1.2 • J (G z.1.1 z.2))
  let a := ((r,(0:ℝ)),ContinuousMap.const ArcTime (X r))
  have hs : ∀ᶠ z in 𝓝 a, ContDiffAt ℝ ∞ F z := by
    have ht : ContinuousAt (fun z : (ℝ × ℝ) × ArcPath => (z.1.1,z.2)) a := by fun_prop
    filter_upwards [ht.eventually hg,ht.fst.eventually hx] with z hz hX
    have h1 : ContDiffAt ℝ ∞ (fun y : (ℝ × ℝ) × ArcPath => X y.1.1) z :=
      hX.comp z contDiff_fst.fst.contDiffAt
    have h2 : ContDiffAt ℝ ∞ (fun y : (ℝ × ℝ) × ArcPath => G y.1.1 y.2) z :=
      hz.comp z (contDiff_fst.fst.prodMk contDiff_snd).contDiffAt
    exact contDiff_snd.contDiffAt.sub ((arcConst.contDiff.contDiffAt.comp z h1).add
      (contDiff_fst.snd.contDiffAt.fun_smul (J.contDiff.contDiffAt.comp z h2)))
  obtain ⟨ψ,hψ,hu⟩ := smooth_branch hs (by filter_upwards with y; simp [F]; rfl)
  refine ⟨ψ,hψ,?_⟩
  filter_upwards [hu] with z hz
  exact sub_eq_zero.symm.trans hz

end Dust.Spectral
