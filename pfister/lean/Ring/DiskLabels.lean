import Ring.ChartBand
import Ring.CloudLimit

noncomputable section
open Set Dust.Finite MeasureTheory Filter Topology
open scoped ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 800000

abbrev Labels := ↥(closedRegion (3/2))
instance labelsCompact : CompactSpace Labels :=
  isCompact_iff_compactSpace.mp (compact_closedRegion _)

def labelVolume := volume.comap (Subtype.val : Labels → XY)

instance labelsFinite : IsFiniteMeasure labelVolume := by
  constructor
  unfold labelVolume
  rw [Measure.comap_apply _ Subtype.val_injective
    (MeasurableEmbedding.subtypeVal (measurableSet_closedRegion _)).measurableSet_image'
    _ MeasurableSet.univ]
  simpa using (compact_closedRegion (3/2)).measure_lt_top (μ := volume)

def initialLabels : C(Labels,XY) := ⟨Subtype.val,continuous_subtypeVal⟩

lemma initial_inside : initialLabels ∈ positions Labels := by
  intro p _
  have h : p.val.1^2+p.val.2^2 ≤ (3/2:ℝ)^2 := p.property
  change p.val.1^2+p.val.2^2 < 4
  linarith

variable {r t : ℝ}

def restrictReal (ht : 1 < t) : Coeff →L[ℝ] C(Labels,ℝ) := by
  let L : Coeff →ₗ[ℝ] C(Labels,ℝ) :=
    { toFun := fun a => ⟨fun i => (sobolevEmbed ht a (xy.symm i.val)).re,
        Complex.continuous_re.comp ((sobolevEmbed ht a).continuous.comp
          (xy.symm.continuous.comp continuous_subtypeVal))⟩
      map_add' := by intros; ext i; simp
      map_smul' := by intros; ext i; simp }
  refine L.mkContinuous ‖sobolevEmbed ht‖ ?_
  intro a
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro i
  change ‖(sobolevEmbed ht a (xy.symm i.val)).re‖ ≤ _
  rw [Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans (((sobolevEmbed ht a).norm_coe_le_norm _).trans
    ((sobolevEmbed ht).le_opNorm a))

def restrictPair (ht : 1 < t) : Pair →L[ℝ] C(Labels,XY) := by
  let L : Pair →ₗ[ℝ] C(Labels,XY) :=
    { toFun := fun a => ⟨fun i => (restrictReal ht a.1 i, restrictReal ht a.2 i),
        (restrictReal ht a.1).continuous.prodMk (restrictReal ht a.2).continuous⟩
      map_add' := by intros; ext <;> simp
      map_smul' := by intros; ext <;> simp }
  refine L.mkContinuous ‖restrictReal ht‖ ?_
  intro a
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro i
  change ‖(restrictReal ht a.1 i, restrictReal ht a.2 i)‖ ≤ _
  rw [Prod.norm_def]
  exact max_le (((restrictReal ht a.1).norm_coe_le_norm i).trans
    (((restrictReal ht).le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_fst_le a) (norm_nonneg _))))
    (((restrictReal ht a.2).norm_coe_le_norm i).trans
    (((restrictReal ht).le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_snd_le a) (norm_nonneg _))))

def labelLinearMap (hr : 1 < r-1) :=
  (restrictPair (show 1 < r by linarith)).prodMap (restrictReal hr)

def diskLabels (hr : 1 < r-1) (a : Pair × Coeff) :=
  (initialLabels,(0 : C(Labels,ℝ))) + labelLinearMap hr a

theorem disk_inside (hr : 1 < r-1) :
    ∃ η : ℝ, 0 < η ∧ ∀ a : Pair × Coeff, ‖a.1‖ < η → (diskLabels hr a).1 ∈ positions Labels := by
  let f := fun x => initialLabels + restrictPair (show 1 < r by linarith) x
  have hc : Continuous f := continuous_const.add (restrictPair _).continuous
  have h0 : f 0 ∈ positions Labels := by simpa [f] using initial_inside
  obtain ⟨η,hη,h⟩ := Metric.mem_nhds_iff.mp (hc.continuousAt (positions_open.mem_nhds h0))
  exact ⟨η,hη,fun a ha => h (by simpa [Metric.mem_ball] using ha)⟩

lemma disk_shape {hr : 1 < r-1} {u : XY → XY} {a : Pair × Coeff}
    (h : ShapeRep hr u a.1) (i : Labels) :
    (diskLabels hr a).1 i = deform (trim u) i := by
  have hi : i.val ∈ closedRegion 2 := by
    have h₁ : i.val.1^2+i.val.2^2 ≤ (3/2:ℝ)^2 := i.property
    change i.val.1^2+i.val.2^2 ≤ 2^2
    linarith
  have h' := h (xy.symm i.val)
  rw [xy.apply_symm_apply] at h'
  unfold deform
  rw [trim_disk u hi]
  change i.val + ((sobolevEmbed (show 1 < r by linarith) a.1.1 (xy.symm i.val)).re,
    (sobolevEmbed (show 1 < r by linarith) a.1.2 (xy.symm i.val)).re) = _
  rw [h'.1,h'.2]
  rfl

lemma disk_weight {hr : 1 < r-1} {w : XY → ℝ} {a : Pair × Coeff}
    (h : Represents hr a.2 w) (i : Labels) : (diskLabels hr a).2 i = w i := by
  change 0 + (sobolevEmbed hr a.2 (xy.symm i.val)).re = _
  rw [zero_add,h,xy.apply_symm_apply,Complex.ofReal_re]

lemma disk_deriv (hr : 1 < r-1) (a : Pair × Coeff) :
    HasFDerivAt (diskLabels hr) (labelLinearMap hr) a :=
  (labelLinearMap hr).hasFDerivAt.const_add _

end Dust.Spectral
