import Ring.RevolveSpin
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open Dust.Finite Real Set MeasureTheory
namespace Dust.Spectral
open Measure
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 2048

private def splitHeight : Space ≃ᵐ ℝ × XY :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).trans
    ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow)

private lemma splitHeight_mp : MeasurePreserving splitHeight := by
  exact ((MeasurePreserving.id (volume : Measure ℝ)).prod (volume_preserving_finTwoArrow ℝ)).comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2)

private lemma splitHeight_back (q : ℝ × XY) :
    splitHeight.symm q = ![q.2.1,q.2.2,q.1] := by
  ext i
  fin_cases i <;> rfl

private def cyl : OpenPartialHomeomorph (ℝ × XY) (ℝ × XY) :=
  (OpenPartialHomeomorph.refl ℝ).prod polarCoord

private lemma cyl_image :
    cyl.symm '' cyl.target =ᵐ[volume] univ := by
  rw [cyl.symm_image_target_eq_source, ← univ_prod_univ, volume_eq_prod]
  exact set_prod_ae_eq .rfl polarCoord_source_ae_eq_univ

private lemma cyl_polar (g : ℝ × XY → ℝ) :
    (∫ x, g x) = ∫ p in cyl.target, p.2.1 * g (cyl.symm p) := by
  let : IsAddHaarMeasure (volume : Measure (ℝ × XY)) := by rw [volume_eq_prod]; infer_instance
  let D := fun p : ℝ × XY => (ContinuousLinearMap.id ℝ ℝ).prodMap (fderivPolarCoordSymm p.2)
  have hd (p : ℝ × XY) : HasFDerivAt cyl.symm (D p) p :=
    (hasFDerivAt_id p.1).prodMap p (hasFDerivAt_polarCoord_symm p.2)
  have ht (p : ℝ × XY) : (D p).det = p.2.1 := by
    have h : (D p).toLinearMap =
        LinearMap.prodMap LinearMap.id (fderivPolarCoordSymm p.2).toLinearMap := rfl
    rw [ContinuousLinearMap.det, h, LinearMap.det_prodMap, LinearMap.det_id, one_mul,
      ← ContinuousLinearMap.det, det_fderivPolarCoordSymm]
  rw [← setIntegral_univ (f:=g), ← setIntegral_congr_set cyl_image,
    integral_image_eq_integral_abs_det_fderiv_smul volume cyl.open_target.measurableSet
      (fun p _ => (hd p).hasFDerivWithinAt) cyl.symm.injOn g]
  refine setIntegral_congr_fun cyl.open_target.measurableSet fun p hp => ?_
  rw [ht, abs_of_pos hp.2.1, smul_eq_mul]

private def reorder : XY × ℝ ≃ᵐ ℝ × XY :=
  (MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl ℝ)).trans MeasurableEquiv.prodAssoc

private lemma reorder_mp : MeasurePreserving reorder := by
  exact volume_preserving_prodAssoc.comp
    (measurePreserving_swap.prod (MeasurePreserving.id (volume : Measure ℝ)))

private lemma cyl_angle (g : XY → ℝ) :
    (∫ p in cyl.target, g (p.2.1,p.1)) = 2 * π * ∫ p in {p : XY | 0 < p.1}, g p := by
  let S := {p : XY | 0 < p.1}
  have h : reorder ⁻¹' cyl.target = S ×ˢ Ioo (-π) π := by
    ext p
    change (True ∧ 0 < p.1.1 ∧ p.2 ∈ Ioo (-π) π) ↔ 0 < p.1.1 ∧ p.2 ∈ Ioo (-π) π
    simp
  rw [← reorder_mp.setIntegral_preimage_emb reorder.measurableEmbedding, h, volume_eq_prod,
    ← Measure.prod_restrict]
  change (∫ x, g x.1 ∂(volume.restrict S).prod (volume.restrict (Ioo (-π) π))) = _
  rw [integral_fun_fst, Measure.real, Measure.restrict_apply_univ, ← Measure.real,
    Real.volume_real_Ioo, max_eq_left (by linarith [Real.pi_pos]), smul_eq_mul,
    show π - -π = 2 * π by ring]

/-- Axial symmetry factors out the azimuth exactly. The formula also holds
for totalized integrals, since the azimuthal interval has finite positive length. -/
theorem cyl_integral_all {f : Space → ℝ} (hs : ∀ θ x, f (spin θ x) = f x) :
    (∫ x, f x) = 2 * Real.pi * ∫ p in {p : XY | 0 < p.1}, p.1 * f ![p.1,0,p.2] := by
  rw [← (splitHeight_mp.symm splitHeight).integral_comp' f, cyl_polar,
    ← cyl_angle (fun p : XY => p.1 * f ![p.1,0,p.2])]
  refine setIntegral_congr_fun cyl.open_target.measurableSet fun p _ => ?_
  rw [splitHeight_back]
  have he : ![(cyl.symm p).2.1,(cyl.symm p).2.2,(cyl.symm p).1] =
      spin p.2.2 ![p.2.1,0,p.1] := by
    change ![p.2.1 * cos p.2.2, p.2.1 * sin p.2.2,p.1] = _
    ext i
    fin_cases i <;> simp [spin,rotation,xy,mul_comm]
  rw [he,hs]

theorem cyl_integral {f : Space → ℝ} (_hi : Integrable f) (hs : ∀ θ x, f (spin θ x) = f x) :
    (∫ x, f x) = 2 * Real.pi * ∫ p in {p : XY | 0 < p.1}, p.1 * f ![p.1,0,p.2] :=
  cyl_integral_all hs
end Dust.Spectral
