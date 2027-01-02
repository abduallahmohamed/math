import Ring.SignedSource

noncomputable section
open scoped ContDiff
namespace Dust.Finite

/-- The logarithmic force kernel is jointly smooth away from its source disk. -/
theorem flat_kernel_smooth :
    ContDiffOn ℝ ∞ (fun z : XY × XY => sample id (fun _ => flatX) z.2 z.1)
      ({p : XY | 4 < p.1^2+p.2^2 ∧ p.1^2+p.2^2 < 16} ×ˢ closedRegion 2) ∧
    ContDiffOn ℝ ∞ (fun z : XY × XY => sample id (fun _ => flatZ) z.2 z.1)
      ({p : XY | 4 < p.1^2+p.2^2 ∧ p.1^2+p.2^2 < 16} ×ˢ closedRegion 2) := by
  have hd (z : XY × XY)
      (hz : z ∈ {p : XY | 4 < p.1^2+p.2^2 ∧ p.1^2+p.2^2 < 16} ×ˢ closedRegion 2) :
      (z.1.1-z.2.1)^2+(z.1.2-z.2.2)^2 ≠ 0 := by
    apply (away_sq (p := z.1) (y := z.2) _).ne'
    intro he
    have h1 := hz.1.1
    have h2 : z.2.1^2+z.2.2^2 ≤ (2:ℝ)^2 := hz.2
    rw [he] at h1
    linarith
  simp only [sample,id_eq,flatX,flatZ]
  constructor <;> apply ContDiffOn.div <;> first | exact hd | fun_prop

end Dust.Finite
#print axioms Dust.Finite.flat_kernel_smooth
