import Ring.Current
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open MeasureTheory Real Set Filter Topology
namespace Dust.Finite

private def strip (L : ℝ) := Ioc (0:ℝ) L ×ˢ Ioo (-π) π

private lemma strip_image {L : ℝ} (hL : 0 < L) :
    polarCoord.symm '' strip L =ᵐ[volume] puncture L := by
  filter_upwards [polarCoord_source_ae_eq_univ] with p hp
  have hs : p ∈ polarCoord.source := hp.mpr (mem_univ _)
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact polar_mem hq.1.1 hq.1.2 q.2
  intro h
  have hq := polarCoord.map_source hs
  refine ⟨polarCoord p, ⟨⟨hq.1,?_⟩,hq.2⟩, polarCoord.left_inv hs⟩
  exact Real.sqrt_le_iff.mpr ⟨hL.le,h.2⟩

private lemma strip_jac {L : ℝ} (D : Scalar) :
    EqOn (Function.uncurry (bulk D))
      (fun p => |(fderivPolarCoordSymm p).det| • Function.uncurry D (polarCoord.symm p))
      (strip L) := by
  intro p hp
  dsimp only
  rw [det_fderivPolarCoordSymm, abs_of_pos hp.1.1]
  rfl

private lemma strip_int {D : Scalar} {L C : ℝ}
    (hc : ContinuousOn (Function.uncurry D) (puncture L))
    (hb : ∀ r ∈ Ioc 0 L, ∀ t : ℝ, ‖bulk D r t‖ ≤ C) :
    IntegrableOn (Function.uncurry (bulk D)) (strip L) := by
  have hs : MeasurableSet (strip L) := measurableSet_Ioc.prod measurableSet_Ioo
  have hcont : ContinuousOn (Function.uncurry (bulk D)) (strip L) :=
    continuous_fst.continuousOn.mul
      (hc.comp continuous_polarCoord_symm.continuousOn (fun p h => polar_mem h.1.1 h.1.2 p.2))
  have hlt : volume (strip L) < ⊤ :=
    lt_of_le_of_lt (measure_mono (prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self))
      (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  apply IntegrableOn.of_bound hlt (hcont.aestronglyMeasurable hs) C
  filter_upwards [ae_restrict_mem hs] with p hp using hb p.1 hp.1 p.2

private lemma strip_inj (L : ℝ) : InjOn polarCoord.symm (strip L) :=
  fun _ hp _ hq e => polarCoord.symm.injOn ⟨hp.1.1,hp.2⟩ ⟨hq.1.1,hq.2⟩ e

/-- The possible inverse-distance singularity at the source is integrable. -/
theorem cartesian_integrable {D : Scalar} {L C : ℝ} (hL : 0<L) (_hC : 0≤C)
    (hc : ContinuousOn (Function.uncurry D) (puncture L))
    (hb : ∀ r ∈ Ioc 0 L, ∀ t : ℝ, ‖bulk D r t‖ ≤ C) :
    IntegrableOn (Function.uncurry D) (puncture L) := by
  have hs : MeasurableSet (strip L) := measurableSet_Ioc.prod measurableSet_Ioo
  rw [← integrableOn_congr_set_ae (strip_image hL),
    integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs
      (fun p _ => (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt) (strip_inj L)]
  exact (strip_int hc hb).congr_fun (strip_jac D) hs

/-- Polar integration over the punctured disk, with the angular seam at zero. -/
theorem cartesian_integral {D : Scalar} {L C : ℝ} (hL : 0<L) (_hC : 0≤C)
    (hc : ContinuousOn (Function.uncurry D) (puncture L))
    (hb : ∀ r ∈ Ioc 0 L, ∀ t : ℝ, ‖bulk D r t‖ ≤ C) :
    (∫ p in puncture L, Function.uncurry D p) =
      ∫ r in Ioc 0 L, ∫ t in Ioc 0 (2*π), bulk D r t := by
  have hs : MeasurableSet (strip L) := measurableSet_Ioc.prod measurableSet_Ioo
  rw [← setIntegral_congr_set (strip_image hL),
    integral_image_eq_integral_abs_det_fderiv_smul volume hs
      (fun p _ => (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt) (strip_inj L),
    ← setIntegral_congr_fun hs (strip_jac D)]
  refine (setIntegral_prod _ (μ := volume) (ν := volume) (s := Ioc 0 L)
    (t := Ioo (-π) π) (strip_int hc hb)).trans ?_
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r _
  have h : Function.Periodic (bulk D r) (2*π) := by
    intro t
    simp [bulk, polarVal]
  have hper := h.intervalIntegral_add_eq (-π) 0
  rw [show -π + 2*π = π by ring, zero_add, intervalIntegral.integral_of_le (by linarith [pi_pos]),
    intervalIntegral.integral_of_le (by positivity)] at hper
  exact (setIntegral_congr_set Ioo_ae_eq_Ioc).trans hper

end Dust.Finite
#print axioms Dust.Finite.cartesian_integrable
#print axioms Dust.Finite.cartesian_integral
