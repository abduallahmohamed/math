import Ring.SmoothRestriction
noncomputable section
open Dust.Finite Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral
variable {a : ℝ} {n : ℕ}
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096


lemma smooth_inverse_add {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : E →L[ℝ] E) (ha : ‖A‖ < 1) :
    ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (ContinuousLinearMap.id ℝ E + A) := by
  have hu : IsUnit (1 + A) := by
    simpa only [sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one (show ‖-A‖ < 1 by simpa using ha)
  rw [← ContinuousLinearMap.ringInverse_eq_inverse]
  exact contDiffAt_ringInverse ℝ hu.unit

lemma smooth_spin_at (h : 1 < a) (q : ℝ × (motionGraph h × ℝ))
    (hq : ‖diskMul h (radiusShift h q)‖ < 1) :
    ContDiffAt ℝ ∞ (cubicSpin h) q := by
  let T := fun v => ContinuousLinearMap.id ℝ (DiskH h) + diskMul h v
  have ht : ContDiff ℝ ∞ T := by
    apply contDiff_const.add
    unfold diskMul
    exact contDiff_const.clm_comp (((strongMul h).contDiff.comp
      (extendH h).contDiff).clm_comp contDiff_const)
  have hi : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (T (radiusShift h q)) :=
    smooth_inverse_add _ hq
  have hb : ContDiffAt ℝ ∞ (fun p => spinInv h (radiusShift h p)) q :=
    hi.comp q (ht.comp (radiusShift_smooth h)).contDiffAt
  exact (contDiffAt_snd.snd).smul ((hb.clm_apply (hb.clm_apply
    (hb.clm_apply contDiffAt_const))).prodMk contDiffAt_const)

theorem smooth_residual (b : 1 < a-1) (hn : a ≤ 2*n) :
    let h : 1 < a := by linarith
    ∃ s ∈ 𝓝 (0 : motionGraph h × ℝ), ∀ᶠ e in 𝓝[>] (0:ℝ),
      ∀ he : e ∈ Ioc (0:ℝ) (1/24), ∀ z ∈ s,
      ContDiffAt ℝ ∞ (thinResidual b hn ⟨e,he⟩) z := by
  intro h
  obtain ⟨η,hη,hc⟩ := smooth_restriction b hn (referenceCap b)
  obtain ⟨W,hW,hw⟩ := spin_small h
  let L := (changeShape b).comp (positionPart h)
  let T := fun z => referenceInput b + L z
  have ht : ContDiff ℝ ∞ T := contDiff_const.add L.contDiff
  have hp := (liftP b).continuous.comp ht.continuous
  have h1 : ‖(liftP b (T 0)).1‖ < η := by
    simp only [T,map_zero,add_zero]
    exact reference_zero b hη
  have h2 : ‖(liftP b (T 0)).2‖ < referenceCap b := by
    simp only [T,map_zero,add_zero]
    exact reference_cap b
  refine ⟨_,inter_mem hW (inter_mem ((hp.fst.norm.tendsto 0).eventually (gt_mem_nhds h1))
    ((hp.snd.norm.tendsto 0).eventually (gt_mem_nhds h2))),?_⟩
  filter_upwards [hc,hw] with e he hs
  intro hi z hz
  have hg : ContDiffAt ℝ ∞ (movingGravity b hn ⟨e,hi⟩) z :=
    (he hi (T z) hz.2.1 hz.2.2).1.comp z ht.contDiffAt
  have hm : ContDiffAt ℝ ∞ (ringMotion b hn) (e,z) :=
    ((((accelPart h).contDiff.comp contDiff_snd).contDiffAt.sub contDiffAt_const).sub
      ((spinOutput h).contDiff.contDiffAt.comp _ (smooth_spin_at h _ (hs z hz.1)))).prodMk
      (((centerMap h).contDiff.comp ((positionPart h).contDiff.comp contDiff_snd)).contDiffAt)
  exact (hm.comp z (contDiffAt_const.prodMk contDiffAt_id)).add
    ((withGravity h).contDiff.contDiffAt.comp z hg)
end Dust.Spectral
