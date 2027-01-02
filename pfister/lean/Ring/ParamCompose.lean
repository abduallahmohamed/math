import Ring.ArcCompose

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Dust.Spectral
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

private def paramPath : (ℝ × ArcPath) →L[ℝ] C(ArcTime, ℝ × OrbitState) :=
  LinearMap.mkContinuous
    { toFun := fun p => ⟨fun t => (p.1, p.2 t), continuous_const.prodMk p.2.continuous⟩
      map_add' := by intros; ext1; rfl
      map_smul' := by intros; ext1; rfl }
    1 (by
      intro p
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg p)]
      intro t
      exact max_le_max le_rfl (p.2.norm_coe_le_norm t))

/-- Smooth composition on continuous paths with a common real parameter. -/
theorem param_compose {U : Set (ℝ × OrbitState)} (ho : IsOpen U)
    {F : ℝ → OrbitState → OrbitState} (hf : ContDiffOn ℝ ∞ (Function.uncurry F) U)
    {r : ℝ} {f : ArcPath} (hu : ∀ t, (r, f t) ∈ U) :
    ∃ G : ℝ → ArcPath → ArcPath,
      (∀ᶠ p in 𝓝 (r,f), ContDiffAt ℝ ∞ (Function.uncurry G) p) ∧
      (∀ᶠ p in 𝓝 (r,f), ∀ t, G p.1 p.2 t = F p.1 (p.2 t)) ∧
      ∀ (v : ArcPath) t, fderiv ℝ (G r) f v t = fderiv ℝ (F r) (f t) (v t) := by
  have hp : paramPath (r,f) ∈ ArcComposition.positions U ArcTime := fun t _ => hu t
  have hn := paramPath.continuous.continuousAt.preimage_mem_nhds
    ((ArcComposition.positions_open ho).mem_nhds hp)
  refine ⟨fun a g => ArcComposition.along hf.continuousOn (paramPath (a,g)),?_,?_,?_⟩
  · filter_upwards [hn] with p h
    exact ((ArcComposition.along_smooth ho hf).contDiffAt ((ArcComposition.positions_open ho).mem_nhds h)).comp p
      paramPath.contDiff.contDiffAt
  · filter_upwards [hn] with p h
    exact ArcComposition.along_apply _ h
  · intro v t
    have hd : HasFDerivAt (fun g : ArcPath => (r,g))
        (ContinuousLinearMap.inr ℝ ℝ ArcPath) f :=
      (hasFDerivAt_const r f).prodMk (hasFDerivAt_id f)
    have he : HasFDerivAt (fun z : OrbitState => (r,z))
        (ContinuousLinearMap.inr ℝ ℝ OrbitState) (f t) :=
      (hasFDerivAt_const r (f t)).prodMk (hasFDerivAt_id (f t))
    have h1 := (ArcComposition.along_deriv ho hf hp).comp f (paramPath.hasFDerivAt.comp f hd)
    have h2 := ((hf.contDiffAt (ho.mem_nhds (hu t))).differentiableAt
      (by simp)).hasFDerivAt.comp (f t) he
    change fderiv ℝ (ArcComposition.along hf.continuousOn ∘ (paramPath ∘ fun g : ArcPath => (r,g))) f v t =
      fderiv ℝ (Function.uncurry F ∘ fun z : OrbitState => (r,z)) (f t) (v t)
    rw [h1.fderiv, h2.fderiv, ContinuousLinearMap.comp_apply, ArcComposition.labelApply_apply,
      ArcComposition.along_apply _ hp]
    rfl

end Dust.Spectral
