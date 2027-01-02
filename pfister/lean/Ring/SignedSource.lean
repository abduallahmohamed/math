import Ring.LabelDrift

noncomputable section
open MeasureTheory Real Set
namespace Dust.Finite

variable {u : XY → XY} {k : NNReal} {s : Set XY} {w F G H I ψ : XY → ℝ}
  {ε R : ℝ} {J K : (XY → ℝ) → ℝ}

lemma WeakPair.difference (ha : WeakPair R F G J) (hb : WeakPair R H I K)
    (hf : IntegrableOn F (closedRegion R)) (hg : IntegrableOn G (closedRegion R))
    (hh : IntegrableOn H (closedRegion R)) (hi : IntegrableOn I (closedRegion R)) :
    WeakPair R (F-H) (G-I) (fun f => J f - K f) := by
  intro f h hz
  have integr {U V : XY → ℝ} (hU : IntegrableOn U (closedRegion R))
      (hV : IntegrableOn V (closedRegion R)) : Integrable (gradientPair U V f) := by
    simpa only [one_mul] using
      (integrable_gradientPair_terms hU hV h (contDiff_const (c := (1 : ℝ))) hz).2
  dsimp only
  rw [← ha f h hz, ← hb f h hz, ← integral_sub (integr hf hg) (integr hh hi)]
  apply integral_congr_ae
  filter_upwards with p
  simp only [gradientPair,Pi.sub_apply]
  ring

lemma equations.difference (ha : equations R ε F G J) (hb : equations R ε H I K) :
    equations R ε (F-H) (G-I) (fun f => J f - K f) := by
  refine ⟨ha.1.sub hb.1,ha.2.1.sub hb.2.1,?_,?_⟩
  · have hl (U V : XY → ℝ) : liftRadius ε (U-V) = liftRadius ε U - liftRadius ε V := by
      ext
      simp [liftRadius,mul_sub]
    rw [hl,hl]
    exact ha.2.2.1.difference hb.2.2.1 (integrableOn_liftRadius _ ha.1)
      (integrableOn_liftRadius _ ha.2.1) (integrableOn_liftRadius _ hb.1)
      (integrableOn_liftRadius _ hb.2.1)
  · simpa only [sub_zero,neg_sub,neg_sub_neg] using
      ha.2.2.2.difference hb.2.2.2 ha.2.1 ha.1.neg hb.2.1 hb.1.neg

def posWeight (w : XY → ℝ) (p : XY) := max (w p) 0

def signedField (u : XY → XY) (s : Set XY) (w : XY → ℝ) (U : XY → Scalar) :=
  physical (labelMass s (posWeight w)) (fun i : s => deform u i) U -
  physical (labelMass s (posWeight (-w))) (fun i : s => deform u i) U

def signedSource (u : XY → XY) (s : Set XY) (w f : XY → ℝ) :=
  -(2*π*∫ i in s, w i * f (deform u i))

theorem LocalChart.signed_source (h : LocalChart u k s) (hs : MeasurableSet s)
    (hw : Measurable w) (hint : IntegrableOn w s) {f : XY → ℝ} (hf : Continuous f) :
    -(2*π*∫ i : s, f (deform u i) ∂labelMass s (posWeight w)) -
    -(2*π*∫ i : s, f (deform u i) ∂labelMass s (posWeight (-w))) = signedSource u s w f := by
  have hm {v : XY → ℝ} (hv : Measurable v) : Measurable (posWeight v) := by
    unfold posWeight
    fun_prop
  have hp (v : XY → ℝ) : ∀ i ∈ s, 0 ≤ posWeight v i := fun i _ => le_max_right _ _
  rw [label_integral hs (hm hw) (hp w) (fun i => f (deform u i)),
    label_integral hs (hm hw.neg) (hp (-w)) (fun i => f (deform u i)),
    neg_sub_neg, ← neg_sub, ← mul_sub]
  have hi {v : XY → ℝ} (hv : IntegrableOn v s) :
      IntegrableOn (fun i => posWeight v i * (fun i => f (deform u i)) i) s := by
    obtain ⟨M,hM⟩ := (compact_closedRegion 4).exists_bound_of_continuousOn hf.continuousOn
    refine (Integrable.pos_part hv).mul_bdd (c := M)
      (hf.comp h.forward.continuous).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hs] with i hi using hM _ (h.image_source i hi)
  rw [← integral_sub (hi hint) (hi hint.neg)]
  unfold signedSource
  congr 2
  apply integral_congr_ae
  filter_upwards with i
  simp only [← sub_mul, posWeight,Pi.neg_apply]
  rcases le_total 0 (w i) with hv|hv
  · rw [max_eq_left hv,max_eq_right (neg_nonpos.mpr hv),sub_zero]
  · rw [max_eq_right hv,max_eq_left (neg_nonneg.mpr hv),zero_sub,neg_neg]

theorem LocalChart.signed_equations (h : LocalChart u k s) (hs : MeasurableSet s)
    (hw : Measurable w) (hint : IntegrableOn w s)
    (he : 0 < ε) (he' : ε ≤ 1/24) :
    let E := signedField u s w
    equations 4 ε (E (radialPart ε 1 0)) (E (radialPart ε 0 1)) (signedSource u s w) ∧
    equations 4 0 (E (fun _ => flatX)) (E (fun _ => flatZ)) (signedSource u s w) := by
  have ha := label_finite (w := posWeight w) hs (Integrable.pos_part hint)
  have hb := label_finite (w := posWeight (-w)) hs (Integrable.pos_part hint.neg)
  have per (v : XY → ℝ) [IsFiniteMeasure (labelMass s v)] :=
    physical_poisson (μ := labelMass s v) (by norm_num : (0:ℝ) < 4)
      he (by linarith) (h.forward.continuous.measurable.comp measurable_subtypeVal)
      (fun i => h.image_source i i.property)
  obtain ⟨pa,pb⟩ := per (posWeight w)
  obtain ⟨na,nb⟩ := per (posWeight (-w))
  have a := pa.difference na
  have b := pb.difference nb
  refine ⟨⟨a.1,a.2.1,?_,a.2.2.2⟩,⟨b.1,b.2.1,?_,b.2.2.2⟩⟩
  · intro f hf hz
    exact (a.2.2.1 f hf hz).trans (h.signed_source hs hw hint hf.continuous)
  · intro f hf hz
    exact (b.2.2.1 f hf hz).trans (h.signed_source hs hw hint hf.continuous)

theorem LocalChart.pull_signed (h : LocalChart u k s) (hs : MeasurableSet s)
    (he : 0 ≤ ε) (he' : ε ≤ 1/24) (eq : equations 4 ε F G (signedSource u s w))
    (hψ : ContDiff ℝ 1 ψ) : labelPDE u s w ε F G ψ := by
  constructor
  · rw [h.cut_pair (eq.unweight he he') eq.1 eq.2.1 hψ,h.pull_drift]
    unfold signedSource
    congr 4
    apply setIntegral_congr_fun hs
    intro i hi
    simp only [Pi.div_apply, Pi.mul_apply,Function.comp_apply,h.left _,
      diskCutoff_one (h.inside i hi),one_mul]
  · rw [h.cut_pair eq.2.2.2 eq.2.1 eq.1.neg hψ,zero_sub]

/-- Signed density directions satisfy both localized equations. -/
theorem signed_label_pde (h : LocalChart u k s) (hs : MeasurableSet s)
    (hw : Measurable w) (hint : IntegrableOn w s)
    (he : 0 < ε) (he' : ε ≤ 1/24) (hψ : ContDiff ℝ 1 ψ) :
    let E := signedField u s w
    labelPDE u s w ε (E (radialPart ε 1 0)) (E (radialPart ε 0 1)) ψ ∧
    labelPDE u s w 0 (E (fun _ => flatX)) (E (fun _ => flatZ)) ψ := by
  obtain ⟨v,z⟩ := h.signed_equations hs hw hint he he'
  exact ⟨h.pull_signed hs he.le he' v hψ, h.pull_signed hs le_rfl (by norm_num) z hψ⟩

/-- At every integrable target the difference represents the original signed integral. -/
theorem signedField_integral (hs : MeasurableSet s) (hw : Measurable w)
    (U : XY → Scalar) (p : XY)
    (hi : IntegrableOn (fun i => w i * sample (deform u) U i p) s) :
    signedField u s w U p = ∫ i in s, w i * sample (deform u) U i p := by
  have hm {v : XY → ℝ} (hv : Measurable v) : Measurable (posWeight v) := by
    unfold posWeight
    fun_prop
  have hp (v : XY → ℝ) : ∀ i ∈ s, 0 ≤ posWeight v i := fun i _ => le_max_right _ _
  have part {v : XY → ℝ} (hv : Measurable v)
      (hint : IntegrableOn (fun i => v i * sample (deform u) U i p) s) :
      IntegrableOn (fun i => posWeight v i * sample (deform u) U i p) s := by
    refine (hint.indicator (measurableSet_le (measurable_const (a := (0 : ℝ))) hv)).congr ?_
    filter_upwards with i
    by_cases h : 0 ≤ v i
    · simp [Set.indicator, h, posWeight]
    · simp [Set.indicator, h, posWeight, max_eq_right (le_of_not_ge h)]
  have hn : IntegrableOn (fun i => (-w) i * sample (deform u) U i p) s := by
    simpa only [Pi.neg_apply,Pi.neg_def,neg_mul] using hi.neg
  unfold signedField
  rw [Pi.sub_apply, physical_integral hs (hm hw) (hp w), physical_integral hs (hm hw.neg) (hp (-w)),
    ← integral_sub (part hw hi) (part hw.neg hn)]
  apply integral_congr_ae
  filter_upwards with i
  simp only [← sub_mul,posWeight,Pi.neg_apply]
  rcases le_total 0 (w i) with hv|hv
  · rw [max_eq_left hv,max_eq_right (neg_nonpos.mpr hv),sub_zero]
  · rw [max_eq_right hv,max_eq_left (neg_nonneg.mpr hv),zero_sub,neg_neg]

end Dust.Finite
#print axioms Dust.Finite.signed_label_pde
#print axioms Dust.Finite.signedField_integral
