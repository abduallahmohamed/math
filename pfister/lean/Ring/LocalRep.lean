import Ring.StretchRadius
import Ring.SampleBound
import Ring.CompactRep

noncomputable section
open MeasureTheory Real Set Dust.Finite
namespace Dust.Spectral

variable {u : XY → XY} {s : Set XY} {k : NNReal} {ε W C : ℝ} {w : XY → ℝ} {U : XY → Scalar}

theorem local_rep (h : LocalChart u k s) (hs : MeasurableSet s)
    (hw : Measurable w) (hW : 0 ≤ W) (hb : ∀ q ∈ s, ‖w q‖ ≤ W)
    (hu : SampleBound u s U C) (hi : IntegrableOn (signedField u s w U) (closedRegion 4)) :
    ∃ x : Coeff, IsRealRep x (localized u (signedField u s w U)) := by
  have hc := hu.pos
  have hk : (k:ℝ) < 1 := NNReal.coe_lt_coe.mpr h.small
  let A := W * (C * (2/(1-(k:ℝ))))
  have ha : 0 ≤ A := by unfold A; have := sub_pos.mpr hk; positivity
  have hsub : s ⊆ closedRegion 3 := by
    intro q hq
    show q.1^2+q.2^2 ≤ 3^2
    linarith [h.inside q hq]
  apply compact_rep (K := A * (2*3*(2*π)))
  · simpa only [mul_one] using h.localized_integrable hi (fun _ => 1) continuous_const
  intro p
  by_cases hp : p ∈ closedRegion 3
  · obtain ⟨hi',hb'⟩ := invRadius_L1 (by norm_num : (0:ℝ) < 3) hp
    have hmajor : ∀ᵐ q ∂volume.restrict s, ‖w q * sample (deform u) U q (deform u p)‖ ≤
        A * invRadius p q := by
      filter_upwards [ae_restrict_mem hs,Measure.ae_ne _ p] with q hq hn
      rw [norm_mul]
      have hm := (hu.bound p hp q hq hn).trans (mul_le_mul_of_nonneg_left (h.inv_bound p q hn) hc)
      exact (mul_le_mul (hb q hq) hm (norm_nonneg _) hW).trans (by unfold A; ring_nf; exact le_rfl)
    have ht := (hi'.mono_set hsub).const_mul A
    have hint : IntegrableOn (fun q => w q * sample (deform u) U q (deform u p)) s :=
      ht.mono' (hw.mul (hu.meas _)).aestronglyMeasurable hmajor
    unfold localized
    rw [signedField_integral hs hw U _ hint,norm_mul]
    have hc' : ‖diskCutoff p‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (diskCutoff_bounds p).1]
      exact (diskCutoff_bounds p).2
    apply (mul_le_of_le_one_left (norm_nonneg _) hc').trans
    apply (norm_integral_le_of_norm_le ht hmajor).trans
    rw [integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ ha
    refine (setIntegral_mono_set hi' ?_ (Filter.Eventually.of_forall hsub)).trans hb'
    filter_upwards with q
    rw [← norm_invRadius]
    exact norm_nonneg _
  · have hz : (3:ℝ)^2 < p.1^2+p.2^2 := lt_of_not_ge hp
    rw [localized,diskCutoff_zero (by linarith),zero_mul,norm_zero]
    positivity
end Dust.Spectral
