import Ring.Density
import Ring.LocalPoisson

noncomputable section
open MeasureTheory Real Set
namespace Dust.Finite

variable {s : Set XY} {X : XY → XY} {A : XY → XY →L[ℝ] XY}
    {w : XY → ℝ} {R ε : ℝ} {f : XY → ℝ}

def testedDisk (s : Set XY) (X : XY → XY) (w : XY → ℝ) (U V : XY → Scalar) (f : XY → ℝ) :=
  ∫ p, ∫ y in s, w y * testPair (U (X y)) (V (X y)) (X y) f p

lemma tested_eq (hs : MeasurableSet s) (hw : Measurable w)
    (hp : ∀ y ∈ s, 0 ≤ w y) (X : XY → XY) (U V : XY → Scalar) (f : XY → ℝ) :
    testedDisk s X w U V f =
      ∫ p, ∫ y : s, testPair (U (X y)) (V (X y)) (X y) f p ∂labelMass s w := by
  apply integral_congr_ae
  filter_upwards with p
  exact (label_integral hs hw hp (fun y => testPair (U (X y)) (V (X y)) (X y) f p)).symm

theorem weighted_poisson (hs : MeasurableSet s) (hw : Measurable w)
    (hp : ∀ y ∈ s, 0 ≤ w y) (hint : IntegrableOn w s)
    (ha : ∀ y ∈ s, HasFDerivWithinAt X (A y) s y) (hi : InjOn X s)
    (hj : ∀ y ∈ s, 0 < (A y).det)
    (hR : 0 < R) (he : 0 < ε) (hε : ε*R ≤ 1/6)
    (hb : ∀ y ∈ s, (X y).1^2+(X y).2^2 ≤ R^2)
    (hf : ContDiff ℝ 1 f) (hz : ∀ p, R^2 ≤ p.1^2+p.2^2 → f p = 0) :
    let rhs := -(2*π*∫ p in X '' s, mappedWeight s X A w p * f p)
    testedDisk s X w (fun y => weightX ε (1+ε*y.1)) (fun y => weightZ ε (1+ε*y.1)) f = rhs ∧
    testedDisk s X w (fun y => force ε (1+ε*y.1) 0 1)
      (fun y x z => -force ε (1+ε*y.1) 1 0 x z) f = 0 ∧
    testedDisk s X w (fun _ => flatX) (fun _ => flatZ) f = rhs ∧
    testedDisk s X w (fun _ => flatZ) (fun _ x z => -flatX x z) f = 0 := by
  have := label_finite hs hint
  have hc : ContinuousOn X s := fun y hy => (ha y hy).continuousWithinAt
  have hy : Measurable (fun y : s => X y) := (continuousOn_iff_continuous_domRestrict.mp hc).measurable
  have h := local_poisson (μ := labelMass s w) hR he hε hy (fun y => hb y y.property) hf hz
  dsimp only
  rw [← density_transport hs hw hp ha hi hj]
  simp only [tested_eq hs hw hp]
  exact h
end Dust.Finite
#print axioms Dust.Finite.weighted_poisson
