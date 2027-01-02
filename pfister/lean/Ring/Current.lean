import Ring.SmoothPair

noncomputable section
open MeasureTheory Real Set Filter Topology
namespace Dust.Finite

abbrev Scalar := ℝ → ℝ → ℝ
def puncture (L : ℝ) := {p : ℝ × ℝ | 0 < p.1^2+p.2^2 ∧ p.1^2+p.2^2 ≤ L^2}

structure Regular (L : ℝ) (F Fx Fz : Scalar) : Prop where
  cont : ContinuousOn (Function.uncurry F) (puncture L)
  dx : ContinuousOn (Function.uncurry Fx) (puncture L)
  dz : ContinuousOn (Function.uncurry Fz) (puncture L)
  path : ∀ (X Z U W : ℝ → ℝ), (∀ r, HasDerivAt X (U r) r) →
    (∀ r, HasDerivAt Z (W r) r) → Continuous U → Continuous W →
    ∀ r, (X r, Z r) ∈ puncture L →
    HasDerivAt (fun t => F (X t) (Z t)) (Fx (X r) (Z r)*U r + Fz (X r) (Z r)*W r) r

def polarVal (F : Scalar) (r t : ℝ) := F (r*cos t) (r*sin t)

def flux (F G : Scalar) (r t : ℝ) :=
  r * (cos t * polarVal F r t + sin t * polarVal G r t)

def bulk (D : Scalar) (r t : ℝ) := r * polarVal D r t

lemma polar_mem {r L : ℝ} (hr : 0 < r) (hl : r ≤ L) (t : ℝ) :
    (r*cos t,r*sin t) ∈ puncture L := by
  have h : (r*cos t)^2 + (r*sin t)^2 = r^2 := by
    rw [mul_pow,mul_pow,← mul_add,cos_sq_add_sin_sq, mul_one]
  exact ⟨h.symm ▸ sq_pos_of_pos hr, h.trans_le (by gcongr)⟩
end Dust.Finite
