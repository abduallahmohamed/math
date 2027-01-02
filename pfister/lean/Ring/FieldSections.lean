import Ring.PhysicalField
import Ring.PhysicalEnvelope
import Ring.Sections

noncomputable section
open MeasureTheory Real Set Filter
namespace Dust.Finite

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
  {Y : α → XY} {U : XY → Scalar} {R C ε : ℝ}

def HasSections (μ : Measure α) (Y : α → XY) (U : XY → Scalar) (R : ℝ) : Prop :=
  (∀ᵐ p ∂volume.restrict (closedRegion R), Integrable (fun i => sample Y U i p) μ) ∧
  IntegrableOn (physical μ Y U) (closedRegion R)

theorem bounded_sections (hR : 0 < R) (hb : ∀ i, Y i ∈ closedRegion R)
    (ht : StronglyMeasurable (Function.uncurry (sample Y U)))
    (hc : 0 ≤ C) (hd : ∀ i p, p ∈ closedRegion R → p ≠ Y i →
      ‖sample Y U i p‖ ≤ C * invRadius (Y i) p) : HasSections μ Y U R := by
  have bound (i : α) : ∀ᵐ p ∂volume.restrict (closedRegion R),
      ‖sample Y U i p‖ ≤ C * invRadius (Y i) p := by
    filter_upwards [ae_restrict_mem (measurableSet_closedRegion R),
      ae_restrict_of_ae (Measure.ae_ne volume (Y i))] with p hp hn using hd i p hp hn
  have hi (i : α) : IntegrableOn (sample Y U i) (closedRegion R) := by
    apply ((invRadius_L1 hR (hb i)).1.const_mul C).mono' _ (bound i)
    exact (ht.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  apply sections (C := C * (2*R*(2*π))) ht hi
  intro i
  obtain ⟨ha,hm⟩ := invRadius_L1 hR (hb i)
  apply (integral_mono_ae (hi i).norm (ha.const_mul C) (bound i)).trans
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hm hc

lemma region_radius (he : 0 < ε) (hr : ε*R ≤ 1/6) {p : XY}
    (hp : p ∈ closedRegion R) (hR : 0 < R) : 1/2 ≤ 1+ε*p.1 := by
  change p.1^2+p.2^2 ≤ R^2 at hp
  have h : -R ≤ p.1 := by nlinarith [sq_nonneg p.2]
  nlinarith

lemma away_sq {p y : XY} (hne : p ≠ y) : 0 < (p.1-y.1)^2+(p.2-y.2)^2 := by
  by_contra! h
  exact hne (Prod.ext (by nlinarith [sq_nonneg (p.2-y.2)]) (by nlinarith [sq_nonneg (p.1-y.1)]))

theorem ring_sections (hR : 0 < R) (he : 0 < ε) (hr : ε*R ≤ 1/6)
    (hy : Measurable Y) (hb : ∀ i, Y i ∈ closedRegion R)
    {a b : ℝ} (hu : a^2+b^2 ≤ 1) : HasSections μ Y (radialPart ε a b) R := by
  apply bounded_sections (U := radialPart ε a b) hR hb (label_force_meas hy a b ε) (by positivity : 0 ≤ 2*π)
  intro i p hp hn
  have h := region_radius he hr hp hR
  have h' : 1/2 ≤ 1+ε*(Y i).1+ε*(p.1-(Y i).1) := by linarith
  unfold invRadius
  rw [← mul_div_assoc,mul_one]
  exact force_bound he (region_radius he hr (hb i) hR) h' hu (away_sq hn)

theorem flat_sections (hR : 0 < R) (hy : Measurable Y) (hb : ∀ i, Y i ∈ closedRegion R) :
    HasSections μ Y (fun _ => flatX) R ∧ HasSections μ Y (fun _ => flatZ) R := by
  have aux (x z t : ℝ) (hd : 0 < x^2+z^2) (h : t^2 ≤ x^2+z^2) :
      ‖t/(x^2+z^2)‖ ≤ 1 * (1 / √(x^2+z^2)) := by
    rw [norm_div,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hd,one_mul]
    have hl := Real.sq_sqrt hd.le
    have hp := Real.sqrt_pos.mpr hd
    have hu : |t| ≤ √(x^2+z^2) := by nlinarith [sq_abs t]
    rw [div_le_div_iff₀ hd hp,one_mul]
    nlinarith [mul_le_mul_of_nonneg_right hu hp.le]
  constructor
  · refine bounded_sections hR hb ?_ zero_le_one ?_
    · apply Measurable.stronglyMeasurable
      unfold Function.uncurry sample flatX
      fun_prop
    intro i p _ hn
    exact aux _ _ _ (away_sq hn) (le_add_of_nonneg_right (sq_nonneg _))
  · refine bounded_sections hR hb ?_ zero_le_one ?_
    · apply Measurable.stronglyMeasurable
      unfold Function.uncurry sample flatZ
      fun_prop
    intro i p _ hn
    exact aux _ _ _ (away_sq hn) (le_add_of_nonneg_left (sq_nonneg _))

end Dust.Finite
