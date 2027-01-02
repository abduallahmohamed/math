import Ring.CylIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
open Dust.Finite MeasureTheory Set Filter
namespace Dust.Spectral.Spatial
variable {f : Space → ℝ}

private def splitNormal : Space ≃ᵐ ℝ × XY :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 1).trans
    ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow)

private lemma splitNormal_mp : MeasurePreserving splitNormal :=
  ((MeasurePreserving.id (volume : Measure ℝ)).prod (volume_preserving_finTwoArrow ℝ)).comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 1)

private lemma splitNormal_back (q : ℝ × XY) :
    splitNormal.symm q = ![q.2.1,q.1,q.2.2] := by
  ext i
  fin_cases i <;> rfl

private lemma vertical_energy {u v : ℝ → ℝ} (hd : ∀ t, HasDerivAt u (v t) t)
    (hv : Continuous v) {a : ℝ} (ha : a ≤ 0) (hz : u a = 0)
    (hi : Integrable (fun t => u t ^ 2 + v t ^ 2)) :
    u 0 ^ 2 ≤ ∫ t, u t ^ 2 + v t ^ 2 := by
  have hu : Continuous u := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hc : Continuous (fun t => v t * u t + u t * v t) := (hv.mul hu).add (hu.mul hv)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := a) (b := 0) (fun t _ => (hd t).mul (hd t)) (hc.intervalIntegrable a 0)
  rw [intervalIntegral.integral_of_le ha,Pi.mul_apply,Pi.mul_apply,hz,zero_mul,sub_zero,← sq] at he
  rw [← he]
  apply le_trans _ (setIntegral_le_integral (s := Ioc a 0) hi
    (Eventually.of_forall fun t => add_nonneg (sq_nonneg _) (sq_nonneg _)))
  exact integral_mono (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self) hi.integrableOn
    (fun t => by dsimp; nlinarith [sq_nonneg (u t - v t)])

private lemma plane_sq {g : Space → ℝ} (hg : Continuous g) (hc : HasCompactSupport g) :
    Integrable (fun p => g p ^ 2) := by
  simp_rw [sq]
  exact (hg.mul hg).integrable_of_hasCompactSupport hc.mul_left

theorem plane_energy (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    (∫ p : XY, f ![p.1,0,p.2]^2) ≤
      (∫ p : Space, f p ^ 2) + ∫ p : Space, (partialD (1 : Fin 3).succ f p)^2 := by
  let D := partialD (1 : Fin 3).succ f
  have hd : Continuous D := (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hs : HasCompactSupport D := hc.fderiv_apply ℝ (spacePart (basis (1 : Fin 3).succ))
  have hi := plane_sq hf.continuous hc
  have hj := plane_sq hd hs
  let G := fun p : Space => f p ^ 2 + D p ^ 2
  have hg : Integrable G := hi.add hj
  have hm := splitNormal_mp.symm splitNormal
  have hk : Integrable (G ∘ splitNormal.symm) (volume.prod volume) :=
    (hm.integrable_comp hg.aestronglyMeasurable).mpr hg
  rw [← integral_add hi hj,← hm.integral_comp' G,
    show (∫ z, G (splitNormal.symm z)) = _ from integral_prod_symm _ hk]
  apply integral_mono_of_nonneg (Eventually.of_forall fun p => sq_nonneg _) hk.integral_prod_right
  obtain ⟨b,hb⟩ := (show IsCompact (tsupport f) from hc).bddBelow_image
    (continuous_apply (1 : Fin 3)).continuousOn
  let a := min b 0 - 1
  filter_upwards [hk.prod_left_ae] with p hp
  simp only [Function.comp_apply,splitNormal_back] at hp ⊢
  let L := fun t : ℝ => (![p.1,t,p.2] : Space)
  have hl (t : ℝ) : HasDerivAt L (spacePart (basis (1 : Fin 3).succ)) t := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i <;> simp [L,spacePart,basis]
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_id _
    · exact hasDerivAt_const _ _
  have hz : f (L a) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro h
    have hba : b ≤ a := hb ⟨L a,h,rfl⟩
    unfold a at hba
    linarith [min_le_left b (0:ℝ)]
  exact vertical_energy (u := f ∘ L) (v := D ∘ L)
    (fun t => ((hf.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt t (hl t))
    (hd.comp (continuous_iff_continuousAt.mpr fun t => (hl t).continuousAt))
    (show a ≤ 0 by unfold a; linarith [min_le_right b (0:ℝ)]) hz hp

end Dust.Spectral.Spatial
