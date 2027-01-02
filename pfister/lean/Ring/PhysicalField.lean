import Ring.WithDensity

noncomputable section
open MeasureTheory Set
namespace Dust.Finite

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {Y : α → XY} {U V : XY → Scalar} {p : XY}

def sample (Y : α → XY) (U : XY → Scalar) (i : α) (p : XY) :=
  U (Y i) (p.1-(Y i).1) (p.2-(Y i).2)

def physical (μ : Measure α) (Y : α → XY) (U : XY → Scalar) (p : XY) :=
  ∫ i, sample Y U i p ∂μ

def gradientPair (F G f : XY → ℝ) (p : XY) :=
  F p * fderiv ℝ f p (1,0) + G p * fderiv ℝ f p (0,1)

def radialPart (ε : ℝ) (a b : ℝ) (y : XY) := force ε (1+ε*y.1) a b

theorem split_pair (hU : Integrable (fun i => sample Y U i p) μ)
    (hV : Integrable (fun i => sample Y V i p) μ) (f : XY → ℝ) (c d : ℝ) :
    (∫ i, (c * sample Y U i p) * fderiv ℝ f p (1,0) +
      (d * sample Y V i p) * fderiv ℝ f p (0,1) ∂μ) =
      gradientPair (fun q => c * physical μ Y U q) (fun q => d * physical μ Y V q) f p := by
  unfold gradientPair physical
  rw [integral_add ((hU.const_mul c).mul_const _) ((hV.const_mul d).mul_const _),
    integral_mul_const, integral_mul_const, integral_const_mul, integral_const_mul]

theorem physical_integral {s : Set XY} {w : XY → ℝ} (hs : MeasurableSet s) (hw : Measurable w)
    (hp : ∀ i ∈ s, 0 ≤ w i) (X : XY → XY) (U : XY → Scalar) (p : XY) :
    physical (labelMass s w) (fun i : s => X i) U p =
      ∫ i in s, w i * sample X U i p :=
  label_integral hs hw hp (fun i => sample X U i p)

end Dust.Finite
