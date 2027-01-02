import Ring.PointRegularity
noncomputable section
open Dust.Finite Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 950000

/-- Only the target varies. The source positions need merely be continuous. -/
theorem off_source {K : Type} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsFiniteMeasure μ]
    {Y : K → XY} (hc : Continuous Y) (U : XY → Scalar)
    (hf : ContDiffOn ℝ ∞ (fun r : XY × XY => sample id U r.2 r.1) pairDomain)
    (x : XY) (hx : ∀ i, (x,Y i) ∈ pairDomain) :
    ContDiffAt ℝ ∞ (physical μ Y U) x := by
  let S := range Y
  have hs : IsCompact S := isCompact_range hc
  have hp : {x} ×ˢ S ⊆ pairDomain := by
    rintro ⟨p,q⟩ ⟨hp,hq⟩
    obtain rfl : p = x := hp
    obtain ⟨i,rfl⟩ := hq
    exact hx i
  obtain ⟨A,B,ha,_,ha',hb',hd⟩ :=
    generalized_tube_lemma isCompact_singleton hs pair_open hp
  have hu : A ×ˢ S ⊆ pairDomain := fun p h => hd ⟨h.1,hb' h.2⟩
  let G := fun p q => sample id U q p
  have hg : ContDiffOn ℝ ∞ (fun p => ∫ q in S, G p q ∂μ.map Y) A :=
    ContDiffOn.parametric_integral (f:=G) (n:=⊤) ha hs Subset.rfl
      (hf.mono hu) (measure_ne_top _ _)
  apply ContDiffOn.contDiffAt _ (ha.mem_nhds (singleton_subset_iff.mp ha'))
  apply hg.congr
  intro p hp
  have ht : ∀ᵐ y ∂μ.map Y, y ∈ S :=
    (ae_map_iff hc.measurable.aemeasurable hs.measurableSet).mpr
      (ae_of_all _ fun i => mem_range_self i)
  have hr := Measure.restrict_eq_self_of_ae_mem ht
  have hv : ContinuousOn (G p) S := by
    exact hf.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ h => hu ⟨hp,h⟩)
  have hm := hv.aestronglyMeasurable (μ := μ.map Y) hs.measurableSet
  rw [hr] at hm
  rw [hr, integral_map hc.measurable.aemeasurable hm]
  rfl

end Dust.Spectral
