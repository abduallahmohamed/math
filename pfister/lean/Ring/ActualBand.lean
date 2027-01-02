import Ring.Trim
import Ring.PushSmooth
import Ring.BandExtension
import Ring.FlatKernel
import Ring.BandKernel

noncomputable section
open Dust.Finite MeasureTheory
open scoped ContDiff
namespace Dust.Spectral
variable {u : XY → XY} {k : NNReal} {s : Set XY} {w : XY → ℝ} {ε : ℝ}
set_option maxHeartbeats 1200000

def annulus := {p : XY | 4 < p.1^2+p.2^2 ∧ p.1^2+p.2^2 < 16}

lemma annulus_open : IsOpen annulus := by
  have hc : Continuous (fun p : XY => p.1^2+p.2^2) := by fun_prop
  exact isOpen_Ioo.preimage hc

lemma displaced_source {p : XY} (hp : p ∈ closedRegion (3/2))
    (hu : ‖u p‖ ≤ 1/4) : deform u p ∈ closedRegion 2 := by
  rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs] at hu
  have hx : (u p).1^2 ≤ 1/16 := by nlinarith [hu.1,sq_abs (u p).1,abs_nonneg (u p).1]
  have hy : (u p).2^2 ≤ 1/16 := by nlinarith [hu.2,sq_abs (u p).2,abs_nonneg (u p).2]
  change p.1^2+p.2^2 ≤ (3/2)^2 at hp
  change (p.1+(u p).1)^2+(p.2+(u p).2)^2 ≤ 2^2
  nlinarith [sq_nonneg (p.1-4*(u p).1),sq_nonneg (p.2-4*(u p).2)]

theorem signed_smooth (h : SmallChange u k) (hs : MeasurableSet s)
    (hi : IntegrableOn w s) (hm : ∀ p ∈ s, deform u p ∈ closedRegion 2)
    {U : XY → Scalar} (hU : ContDiffOn ℝ ∞ (fun z : XY × XY => sample id U z.2 z.1)
      (annulus ×ˢ closedRegion 2)) : ContDiffOn ℝ ∞ (signedField u s w U) annulus := by
  have ha := label_finite (w := posWeight w) hs (Integrable.pos_part hi)
  have hb := label_finite (w := posWeight (-w)) hs (Integrable.pos_part hi.neg)
  have hy : Measurable (fun i : s => deform u i) :=
    h.forward.continuous.measurable.comp measurable_subtypeVal
  exact (physical_smooth (μ := labelMass s (posWeight w)) annulus_open hy
    (fun i => hm i i.property) hU).sub (physical_smooth (μ := labelMass s (posWeight (-w)))
      annulus_open hy (fun i => hm i i.property) hU)

theorem actual_band {t : ℝ} (ht : 1 < t) (h : SmallChange (trim u) k)
    (hs : MeasurableSet s) (hi : IntegrableOn w s)
    (hm : ∀ p ∈ s, deform (trim u) p ∈ closedRegion 2)
    (he : 0 < ε) (he' : ε ≤ 1/24) :
    let E := signedField (trim u) s w
    ActiveBand ht (trim u) (E (radialPart ε 1 0)) (E (radialPart ε 0 1)) ∧
    ActiveBand ht (trim u) (E (fun _ => flatX)) (E (fun _ => flatZ)) := by
  have per {U : XY → Scalar} (hU : ContDiffOn ℝ ∞ (fun z : XY × XY => sample id U z.2 z.1)
      (annulus ×ˢ closedRegion 2)) :=
    band_extension ht (trim_band u) (signed_smooth h hs hi hm hU)
  obtain ⟨a,ha⟩ := per (ring_kernel_smooth he he' 1 0)
  obtain ⟨b,hb⟩ := per (ring_kernel_smooth he he' 0 1)
  obtain ⟨c,hc⟩ := per flat_kernel_smooth.1
  obtain ⟨d,hd⟩ := per flat_kernel_smooth.2
  exact ⟨⟨(a,b),ha,hb⟩,⟨(c,d),hc,hd⟩⟩
end Dust.Spectral
