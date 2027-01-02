import Ring.CollarOrbit

open Real Set

namespace Dust.Spectral

private lemma arc_const {f : ℝ → ℝ}
    (hd : ∀ t ∈ Icc (0:ℝ) π, HasDerivWithinAt f 0 (Icc 0 π) t)
    {x y : ℝ} (hx : x ∈ Icc 0 π) (hy : y ∈ Icc 0 π) : f x = f y := by
  apply (convex_Icc (0:ℝ) π).is_const_of_fderivWithin_eq_zero
    (fun t ht => (hd t ht).differentiableWithinAt) _ hx hy
  intro t ht
  apply ContinuousLinearMap.ext_ring
  exact (hd t ht).derivWithin (uniqueDiffOn_Icc pi_pos t ht)

/-- On the half-turn the endpoint conditions eliminate the constant mode
and the oscillator of frequency √2. -/
theorem arc_scalar {A B P Q : ℝ → ℝ}
    (ha : ∀ t ∈ Icc (0:ℝ) π, HasDerivWithinAt A (P t) (Icc 0 π) t)
    (hb : ∀ t ∈ Icc (0:ℝ) π, HasDerivWithinAt B (Q t - 2*A t) (Icc 0 π) t)
    (hp : ∀ t ∈ Icc (0:ℝ) π, HasDerivWithinAt P (2*Q t - 2*A t) (Icc 0 π) t)
    (hq : ∀ t ∈ Icc (0:ℝ) π, HasDerivWithinAt Q 0 (Icc 0 π) t)
    (hb0 : B 0=0) (hbe : B π=0) (hp0 : P 0=0) (hpe : P π=0) :
    ∀ t ∈ Icc (0:ℝ) π, A t = 0 ∧ B t=0 ∧ P t=0 ∧ Q t=0 := by
  have h0 : (0:ℝ) ∈ Icc 0 π := left_mem_Icc.mpr pi_pos.le
  have he : π ∈ Icc 0 π := right_mem_Icc.mpr pi_pos.le
  have drift (t : ℝ) (ht : t ∈ Icc 0 π) :
      HasDerivWithinAt (fun r => B r - P r + r * Q r) 0 (Icc 0 π) t := by
    apply (((hb t ht).sub (hp t ht)).add
      ((hasDerivWithinAt_id t _).mul (hq t ht))).congr_deriv
    simp only [id]
    ring
  have qe : Q π = 0 := by
    have h := arc_const drift he h0
    simpa [hb0,hbe,hp0,hpe,pi_ne_zero] using h
  have qz (t : ℝ) (ht : t ∈ Icc 0 π) : Q t = 0 := (arc_const hq ht he).trans qe
  let w := √(2:ℝ)
  have hw : w^2 = 2 := sq_sqrt (by norm_num)
  have hw0 : 0 < w := by unfold w; positivity
  have hs : sin (w*π) < 0 := by
    have hl : 1 < w := by nlinarith
    have hu : w < 2 := by nlinarith
    have h := sin_pos_of_pos_of_lt_pi
      (show 0 < w*π-π by nlinarith [pi_pos]) (by nlinarith [pi_pos])
    rw [sin_sub_pi] at h
    linarith
  have phase (t : ℝ) (ht : t ∈ Icc 0 π) :
      HasDerivWithinAt (fun r => w * A r * sin (w*r) + P r * cos (w*r)) 0 (Icc 0 π) t := by
    have d := (hasDerivWithinAt_id t (Icc 0 π)).const_mul w
    apply ((((ha t ht).const_mul w).mul d.sin).add ((hp t ht).mul d.cos)).congr_deriv
    simp only [id, qz t ht]
    linear_combination (A t * cos (w*t)) * hw
  have ae : A π = 0 := by
    have h := arc_const phase he h0
    simpa [hp0,hpe,hs.ne,hw0.ne'] using h
  have energy (t : ℝ) (ht : t ∈ Icc 0 π) :
      HasDerivWithinAt (fun r => 2 * A r^2 + P r^2) 0 (Icc 0 π) t := by
    apply ((((ha t ht).pow 2).const_mul 2).add ((hp t ht).pow 2)).congr_deriv
    norm_num [qz t ht]
    ring
  intro t ht
  have h := arc_const energy ht he
  rw [ae,hpe] at h
  have az : A t = 0 := by nlinarith [sq_nonneg (P t)]
  have pz : P t = 0 := by nlinarith [sq_nonneg (A t)]
  exact ⟨az,by simpa [pz,qz t ht,hb0,hp0] using arc_const drift ht h0,pz,qz t ht⟩

end Dust.Spectral
