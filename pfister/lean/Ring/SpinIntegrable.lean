import Ring.Spin
import Ring.ActualIntegral

noncomputable section
open MeasureTheory Real Set Dust.Finite
namespace Dust.Spin

private theorem dominated_pair {s : Set XY} {F : XY × XY → ℝ} {A : ℝ}
    (hsub : s ⊆ closedRegion 3) (hs : MeasurableSet s) (ha : 0 ≤ A)
    (hf : StronglyMeasurable F)
    (bound : ∀ p ∈ s, ∀ᵐ q ∂volume.restrict s, ‖F (p,q)‖ ≤ A * invRadius p q) :
    Integrable F ((volume.restrict s).prod (volume.restrict s)) := by
  let μ := volume.restrict s
  have : IsFiniteMeasure μ := ⟨by
    unfold μ; rw [Measure.restrict_apply_univ]
    exact (measure_mono hsub).trans_lt (compact_closedRegion 3).measure_lt_top⟩
  have hint (p : XY) (hp : p ∈ s) : Integrable (fun q => F (p,q)) μ :=
    (((invRadius_L1 (by norm_num : (0:ℝ) < 3) (hsub hp)).1.mono_set hsub).const_mul A).mono'
      (hf.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable (bound p hp)
  change Integrable F (μ.prod μ)
  refine (integrable_prod_iff hf.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · exact (ae_restrict_mem hs).mono hint
  refine (integrable_const (A * (2*3*(2*π)))).mono'
    hf.norm.integral_prod_right'.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hs] with p hp
  obtain ⟨hi,hi'⟩ := invRadius_L1 (by norm_num : (0:ℝ) < 3) (hsub hp)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  apply (integral_mono_ae (hint p hp).norm ((hi.mono_set hsub).const_mul A) (bound p hp)).trans
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ ha
  refine (setIntegral_mono_set hi ?_ (Filter.Eventually.of_forall hsub)).trans hi'
  filter_upwards with q
  rw [← norm_invRadius]
  exact norm_nonneg _

private theorem radial_meas {u : XY → XY} {k : NNReal} {ε : ℝ} {w : XY → ℝ}
    (h : SmallChange u k) (hw : Continuous w) :
    StronglyMeasurable (fun p : XY × XY => w p.1 * (w p.2 *
      sample (deform u) (radialPart ε 1 0) p.2 (deform u p.1))) := by
  have hy := h.forward.continuous.measurable
  have hm := (label_force_meas hy 1 0 ε).comp_measurable
    (measurable_snd.prodMk (hy.comp measurable_fst))
  exact (hw.measurable.comp measurable_fst).stronglyMeasurable.mul
    ((hw.measurable.comp measurable_snd).stronglyMeasurable.mul hm)

/-- The deformed ring has finite absolute radial interaction. The diagonal
is null, and all target labels share one inverse-distance integral bound. -/
theorem radial_integrable {u : XY → XY} {k : NNReal} {s : Set XY} {ε : ℝ} {w : XY → ℝ}
    (h : LocalChart u k s) (hs : MeasurableSet s) (he : 0 < ε) (he' : ε ≤ 1/24)
    (hw : Continuous w) :
    let μ := volume.restrict s
    Integrable (fun p : XY × XY => w p.1 * (w p.2 * radialForce ε
      (fun x => (deform u x).1) (fun x => (deform u x).2) p)) (μ.prod μ) := by
  intro μ
  have hsub : s ⊆ closedRegion 3 := by
    intro p hp
    show p.1^2+p.2^2 ≤ 3^2
    linarith [h.inside p hp]
  obtain ⟨M,hM⟩ := (compact_closedRegion 3).exists_bound_of_continuousOn hw.continuousOn
  let W := max M 0
  have hW : 0 ≤ W := le_max_right _ _
  have hb (p : XY) (hp : p ∈ s) : ‖w p‖ ≤ W :=
    (hM p (hsub hp)).trans (le_max_left _ _)
  have hu := h.ring_sample he he' (a := 1) (b := 0) (by norm_num)
  let F := fun p : XY × XY => w p.1 * (w p.2 *
    sample (deform u) (radialPart ε 1 0) p.2 (deform u p.1))
  have hf : StronglyMeasurable F := radial_meas (ε := ε) h.toSmallChange hw
  have hk : (k:ℝ) < 1 := NNReal.coe_lt_coe.mpr h.small
  let A := W * (W * (2*π * (2/(1-(k:ℝ)))))
  have ha : 0 ≤ A := by unfold A; have := sub_pos.mpr hk; positivity
  have bound (p : XY) (hp : p ∈ s) :
      ∀ᵐ q ∂μ, ‖F (p,q)‖ ≤ A * invRadius p q := by
    filter_upwards [ae_restrict_mem hs,Measure.ae_ne _ p] with q hq hn
    have hm := (hu.bound p (hsub hp) q hq hn).trans
      (mul_le_mul_of_nonneg_left (h.inv_bound p q hn) hu.pos)
    dsimp only [F]
    rw [norm_mul, norm_mul]
    exact (mul_le_mul (hb p hp) (mul_le_mul (hb q hq) hm (norm_nonneg _) hW)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hW).trans (by unfold A; simp only [mul_assoc]; exact le_rfl)
  exact dominated_pair hsub hs ha hf bound

end Dust.Spin
#print axioms Dust.Spin.radial_integrable
