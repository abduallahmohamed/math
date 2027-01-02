import Ring.Flux

noncomputable section
open MeasureTheory
namespace Dust.Finite

def bandValue (u : XY → XY) (F G : XY → ℝ) (p : XY) :=
  F (deform u p) * fderiv ℝ diskCutoff p (cofX u p) +
  G (deform u p) * fderiv ℝ diskCutoff p (cofZ u p)

theorem band_value {u : XY → XY} {k : NNReal} (h : SmallChange u k) (F G ψ : XY → ℝ) :
    bandPair u F G ψ = ∫ p, bandValue u F G p * ψ p := by
  apply integral_congr_ae
  filter_upwards with p
  simp only [bandValue, Pi.mul_apply, Function.comp_apply, h.left p,
    ← h.cof_x p, ← h.cof_z p, map_smul, smul_eq_mul, abs_of_pos (h.positive p)]
  ring

lemma expand_cut (p v : XY) :
    fderiv ℝ diskCutoff p v = v.1 * fderiv ℝ diskCutoff p (1,0) +
      v.2 * fderiv ℝ diskCutoff p (0,1) := by
  have hv : v = v.1 • ((1,0) : XY) + v.2 • ((0,1) : XY) := by simp
  calc
    _ = fderiv ℝ diskCutoff p (v.1 • ((1,0) : XY) + v.2 • ((0,1) : XY)) :=
      congrArg (fderiv ℝ diskCutoff p) hv
    _ = _ := by rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

lemma bandValue_zero {p : XY} (hp : p.1^2+p.2^2 ≤ 4 ∨ 9 ≤ p.1^2+p.2^2)
    (u : XY → XY) (F G : XY → ℝ) : bandValue u F G p = 0 := by
  simp [bandValue, diskCutoff_deriv_zero hp]

end Dust.Finite
#print axioms Dust.Finite.band_value
#print axioms Dust.Finite.expand_cut
#print axioms Dust.Finite.bandValue_zero
