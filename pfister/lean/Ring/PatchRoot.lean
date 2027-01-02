import Ring.PatchResolvent

noncomputable section
open Filter Topology
open scoped ContDiff
namespace Dust.Spectral.Spatial
variable {s : ℝ}

/-- The correction to the square root at one solves a normalized equation
whose derivative in the correction variable is the identity at zero. -/
theorem piece_root (hs : 3/2 < s) :
    ∃ R : Pieces → Pieces, R 0 = 0 ∧ ContDiffAt ℝ ∞ R 0 ∧
      ∀ᶠ a in 𝓝 (0 : Pieces), let b := R a
        (2:ℝ) • b.1 + strongMul hs b.1 b.1 = a.1 ∧
        ∀ j, (2:ℝ) • b.2 j + strongMul hs (b.2 j) (b.2 j) = a.2 j := by
  obtain ⟨T,ht,ht0,hT⟩ := patch_multiplier hs
  let F : Pieces × Pieces → Pieces := fun z =>
    z.2 + (1/2:ℝ) • (T z.2 z.2 - z.1)
  have smooth : ContDiffAt ℝ ∞ F (0,0) := by unfold F; fun_prop
  have hz : F (0,0) = 0 := by simp [F]
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have H := (smooth.differentiableAt hn).hasFDerivAt.comp (0 : Pieces)
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : Pieces) (0 : Pieces))
  have D : HasFDerivAt (F ∘ fun y => (0, y)) (ContinuousLinearMap.id ℝ Pieces) 0 := by
    have d := hasFDerivAt_id (𝕜 := ℝ) (0 : Pieces)
    have h := d.add ((((ht.differentiable hn 0).hasFDerivAt.clm_apply d).sub_const
      (0 : Pieces)).const_smul (1/2:ℝ))
    convert h using 1
    · funext v; simp [F]
    · simp [ht0]
  have inv : ((fderiv ℝ F (0,0)).comp
      (ContinuousLinearMap.inr ℝ Pieces Pieces)).IsInvertible :=
    ⟨ContinuousLinearEquiv.refl ℝ Pieces, D.unique H⟩
  let R := smooth.implicitFunction hn inv
  refine ⟨R,smooth.implicitFunction_apply_self hn inv,
    smooth.contDiffAt_implicitFunction hn inv,?_⟩
  have he : ∀ᶠ a in 𝓝 (0 : Pieces), F (a,R a) = 0 := by
    simpa only [hz] using smooth.eventually_apply_implicitFunction hn inv
  filter_upwards [he] with a ha
  have h := congrArg (fun z : Pieces => (2:ℝ) • z) ha
  simp only [F,smul_add,smul_smul,show (2:ℝ)*(1/2) = 1 by norm_num,one_smul,
    smul_zero,← add_sub_assoc,sub_eq_zero] at h
  constructor
  · simpa only [Prod.fst_add,Prod.smul_fst,(hT _ _).1] using congrArg Prod.fst h
  intro j
  simpa only [Prod.snd_add,Prod.smul_snd,add_apply,smul_apply,(hT _ _).2] using
    congrArg (fun z : Pieces => z.2 j) h

end Dust.Spectral.Spatial
