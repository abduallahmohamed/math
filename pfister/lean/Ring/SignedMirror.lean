import Ring.ClockSpin
import Ring.SignedSource

open Dust.Finite Dust.Clock Set MeasureTheory
noncomputable section
namespace Dust.Spectral

private lemma disk_mirror (f : XY → ℝ) :
    (∫ y in closedRegion (3/2), f y) =
      ∫ y in closedRegion (3/2), f (y.1,-y.2) := by
  have hp : MeasurePreserving (fun y : XY => (y.1,-y.2)) volume volume :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod
      (Measure.measurePreserving_neg (volume : Measure ℝ))
  have he : MeasurableEmbedding (fun y : XY => (y.1,-y.2)) :=
    ((Homeomorph.refl ℝ).prodCongr (Homeomorph.neg ℝ)).measurableEmbedding
  have hs : (fun y : XY => (y.1,-y.2)) ⁻¹' closedRegion (3/2) = closedRegion (3/2) := by
    ext
    simp [closedRegion]
  rw [← hp.setIntegral_preimage_emb he f, hs]

private lemma force_even (e S x z : ℝ) :
    force e S 1 0 x (-z) = force e S 1 0 x z := by
  simp [force,component,sep]

private lemma force_odd (e S x z : ℝ) :
    force e S 0 1 x (-z) = -force e S 0 1 x z := by
  simp [force,component,sep,neg_div,integral_neg]

private lemma positive_mirror {u : XY → XY}
    (hm : ∀ x ∈ closedRegion 2, u (x.1,-x.2) = ((u x).1,-(u x).2))
    (e : ℝ) {x : XY} (hx : x ∈ closedRegion 2)
    {w : XY → ℝ} (hw : Measurable w) (he : ∀ y : XY, w (y.1,-y.2) = w y) :
    let E := physical (labelMass (closedRegion (3/2)) (posWeight w))
      (fun i : closedRegion (3/2) => deform u i)
    E (radialPart e 1 0) (deform u (x.1,-x.2)) = E (radialPart e 1 0) (deform u x) ∧
    E (radialPart e 0 1) (deform u (x.1,-x.2)) = -E (radialPart e 0 1) (deform u x) := by
  have hmeas : Measurable (posWeight w) := hw.max measurable_const
  have hp : ∀ i ∈ closedRegion (3/2), 0 ≤ posWeight w i := fun i _ => le_max_right _ _
  have hs := measurableSet_closedRegion (3/2)
  have hd (p : XY) (h : p ∈ closedRegion 2) :
      deform u (p.1,-p.2) = ((deform u p).1,-(deform u p).2) := by
    simp [deform,hm p h, add_comm]
  have ht (p : XY) (h : p ∈ closedRegion (3/2)) : p ∈ closedRegion 2 := by
    change p.1^2+p.2^2 ≤ (3/2:ℝ)^2 at h
    change p.1^2+p.2^2 ≤ (2:ℝ)^2
    linarith
  dsimp only
  simp only [physical_integral hs hmeas hp]
  constructor
  · rw [disk_mirror]
    apply setIntegral_congr_fun hs
    intro y hy
    simp only [sample,radialPart,hd x hx,hd y (ht y hy),posWeight,he y]
    rw [show -(deform u x).2 - -(deform u y).2 = -((deform u x).2 - (deform u y).2) by ring,
      force_even]
  · rw [disk_mirror,← integral_neg]
    apply setIntegral_congr_fun hs
    intro y hy
    simp only [sample,radialPart,hd x hx,hd y (ht y hy),posWeight,he y]
    rw [show -(deform u x).2 - -(deform u y).2 = -((deform u x).2 - (deform u y).2) by ring,
      force_odd,mul_neg]

theorem signed_mirror {u : XY → XY}
    (hm : ∀ x ∈ closedRegion 2, u (x.1,-x.2) = ((u x).1,-(u x).2))
    (e : ℝ) {x : XY} (hx : x ∈ closedRegion 2) :
    let E := signedField u (closedRegion (3/2)) density
    E (radialPart e 1 0) (deform u (x.1,-x.2)) = E (radialPart e 1 0) (deform u x) ∧
    E (radialPart e 0 1) (deform u (x.1,-x.2)) = -E (radialPart e 0 1) (deform u x) := by
  have hd (y : XY) : density (y.1,-y.2) = density y := by simp [density,rad]
  have hv := Dust.Clock.density_smooth.continuous.measurable
  obtain ⟨a,b⟩ := positive_mirror hm e hx hv hd
  obtain ⟨c,d⟩ := positive_mirror hm e hx hv.neg (by intro y; simp [hd y])
  simp only [signedField, Pi.sub_apply, a,b,c,d,neg_sub_neg,neg_sub,and_self]

end Dust.Spectral
#print axioms Dust.Spectral.signed_mirror
