import Ring.DiskForce
noncomputable section
open MeasureTheory Real Set Dust.Finite
namespace Dust.Spectral

variable {u : XY → XY} {s : Set XY} {k : NNReal} {ε W C : ℝ} {w : XY → ℝ} {U : XY → Scalar}

theorem sample_integral (h : LocalChart u k s) (hs : MeasurableSet s)
    (hw : Measurable w) (hW : 0 ≤ W) (hb : ∀ q ∈ s, ‖w q‖ ≤ W)
    (hu : SampleBound u s U C) (p : XY) (hp : p ∈ closedRegion 3) :
    IntegrableOn (fun q => w q * sample (deform u) U q (deform u p)) s ∧
    signedField u s w U (deform u p) = ∫ q in s, w q * sample (deform u) U q (deform u p) := by
  have hc := hu.pos
  have hk : (k:ℝ) < 1 := NNReal.coe_lt_coe.mpr h.small
  let A := W * (C * (2/(1-(k:ℝ))))
  have ha : 0 ≤ A := by unfold A; have := sub_pos.mpr hk; positivity
  have hsub : s ⊆ closedRegion 3 := by
    intro q hq
    show q.1^2+q.2^2 ≤ 3^2
    linarith [h.inside q hq]
  obtain ⟨hi',hb'⟩ := invRadius_L1 (by norm_num : (0:ℝ) < 3) hp
  have hmajor : ∀ᵐ q ∂volume.restrict s, ‖w q * sample (deform u) U q (deform u p)‖ ≤
      A * invRadius p q := by
    filter_upwards [ae_restrict_mem hs,Measure.ae_ne _ p] with q hq hn
    rw [norm_mul]
    have hm := (hu.bound p hp q hq hn).trans (mul_le_mul_of_nonneg_left (h.inv_bound p q hn) hc)
    exact (mul_le_mul (hb q hq) hm (norm_nonneg _) hW).trans (by unfold A; ring_nf; exact le_rfl)
  have ht := (hi'.mono_set hsub).const_mul A
  have hint : IntegrableOn (fun q => w q * sample (deform u) U q (deform u p)) s :=
    ht.mono' (hw.mul (hu.meas _)).aestronglyMeasurable hmajor
  exact ⟨hint,signedField_integral hs hw U _ hint⟩

end Dust.Spectral
