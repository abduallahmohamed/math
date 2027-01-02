import Ring.AngleData

open Real Set
open scoped ContDiff
noncomputable section
namespace Dust.Finite

/-- Even when the compactifying factor vanishes, the normalized chord
keeps the denominator positive. -/
theorem angleDen_pos {q : Angular} {p : SpacePair}
    (hq : q ∈ angleBox) (hp : p ∈ away) : 0 < angleDen q p := by
  obtain ⟨⟨he,he'⟩,_,⟨hc,_⟩,_,hs⟩ := hq
  obtain ⟨h₁,h₂,hd⟩ := hp
  have h1 := mul_le_mul_of_nonneg_left (abs_lt.mp h₁).1.le he
  have h2 := mul_le_mul_of_nonneg_left (abs_lt.mp h₂).1.le he
  have hr : 0 < 1+q.1*p.1 := by linarith only [he',h1]
  have ht : 0 < 1+q.1*p.1+q.1*p.2.1 := by linarith only [he',h1,h2]
  have hrt := mul_pos (mul_pos (show (0:ℝ) < 4 by norm_num) hr) ht
  unfold angleDen
  rcases hc.eq_or_lt with hz|hz
  · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith only [hs,hz]) hd)
      (mul_nonneg hrt.le hc)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) hd.le) (mul_pos hrt hz)

theorem angle_smooth (a b : ℝ) {q : Angular} {p : SpacePair}
    (hq : q ∈ angleBox) (hp : p ∈ away) :
    ContDiffAt ℝ ∞ (fun r : Angular × SpacePair => angleKernel a b r.1 r.2) (q,p) := by
  have hd := angleDen_pos hq hp
  have hp' := (mul_pos hd (sqrt_pos.mpr hd)).ne'
  unfold angleKernel angleDen
  fun_prop (disch := first | exact hp' | exact hd.ne')

end Dust.Finite
#print axioms Dust.Finite.angleDen_pos
#print axioms Dust.Finite.angle_smooth
