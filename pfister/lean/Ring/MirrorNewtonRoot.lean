import Ring.SmoothBranch

noncomputable section
open Filter Topology Set Asymptotics
namespace Dust.Spectral
variable {a : ℝ} {n : ℕ}
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

/-- The Newtonian residual in its reflection-symmetric target. Only its germ
where the ambient residual lies in the range of the inclusion is used. -/
def mirrorNewton (b : 1 < a-1) (hn : a ≤ 2*n) (e : ThinIndex) :
    let h : 1 < a := by linarith
    (motionGraph h × ℝ) → mirrorDisk h × ℝ :=
  Function.invFun (mirrorIn (show 1 < a by linarith)) ∘ thinResidual b hn e

/-- The restricted residual has exactly the zero and derivative required by
the second implicit function theorem. -/
theorem mirror_newton_root (b : 1 < a-1) (hn : a ≤ 2*n) (e : ThinIndex) :
    let h : 1 < a := by linarith
    ∀ z : motionGraph h × ℝ, SmoothRoot b hn e z →
      (∀ᶠ w in 𝓝 z, thinResidual b hn e w ∈ Set.range (mirrorIn h)) →
      thinResidual b hn e =ᶠ[𝓝 z] mirrorIn h ∘ mirrorNewton b hn e ∧
      mirrorNewton b hn e z = 0 ∧
      (fderiv ℝ (mirrorNewton b hn e) z).IsInvertible := by
  intro h z hz hr
  have he : thinResidual b hn e =ᶠ[𝓝 z] mirrorIn h ∘ mirrorNewton b hn e := by
    filter_upwards [hr] with w hw
    exact (Function.invFun_eq hw).symm
  refine ⟨he,(mirrorIn h).injective ?_,?_⟩
  · rw [map_zero]
    exact he.eq_of_nhds.symm.trans hz.1.1
  obtain ⟨B,hB⟩ := hz.1.2.2.2.1
  have hder : HasFDerivAt (thinResidual b hn e)
      ((mirrorIn h).toContinuousLinearMap.comp B.toContinuousLinearMap) z := by
    rw [← show fderiv ℝ (thinResidual b hn e) z =
        (mirrorIn h).toContinuousLinearMap.comp B.toContinuousLinearMap from
          ContinuousLinearMap.ext hB]
    exact (hz.2.differentiableAt (by simp)).hasFDerivAt
  have hd := (hz.2.hasStrictFDerivAt hder (by simp)).congr_of_eventuallyEq he
  have hs : HasStrictFDerivAt (mirrorNewton b hn e) B.toContinuousLinearMap z := by
    rw [hasStrictFDerivAt_iff_isLittleO,isLittleO_iff] at hd ⊢
    exact hd
  rw [hs.hasFDerivAt.fderiv]
  exact ⟨B,rfl⟩

/-- Choose the neighborhood before selecting the positive thickness and root. -/
theorem mirror_newton_near (b : 1 < a-1) (hn : a ≤ 2*n) :
    let h : 1 < a := by linarith
    ∃ t ∈ 𝓝 (0 : motionGraph h × ℝ), ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ he : e ∈ Ioc (0:ℝ) (1/24),
      ∀ z ∈ t, SmoothRoot b hn ⟨e,he⟩ z →
        thinResidual b hn ⟨e,he⟩ =ᶠ[𝓝 z] mirrorIn h ∘ mirrorNewton b hn ⟨e,he⟩ ∧
        mirrorNewton b hn ⟨e,he⟩ z = 0 ∧
        (fderiv ℝ (mirrorNewton b hn ⟨e,he⟩) z).IsInvertible := by
  intro h
  obtain ⟨t,ht,hr⟩ := thin_range b hn
  refine ⟨interior t,interior_mem_nhds.mpr ht,?_⟩
  filter_upwards [hr] with e he
  intro hi z hz hroot
  apply mirror_newton_root b hn ⟨e,hi⟩ z hroot
  filter_upwards [mem_interior_iff_mem_nhds.mp hz] with w hw
  exact (he hi w hw).2

end Dust.Spectral
