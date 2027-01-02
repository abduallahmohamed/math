import Ring.LimitPoisson

open Dust.Finite Real
namespace Dust.Spectral
set_option maxHeartbeats 1000000

/-- The radial and vertical Newton kernels at azimuth zero, including
the mass normalization and the conversion to scaled coordinates. -/
theorem force_angle (ε : ℝ) (W : XY → XY) (p q : XY) (k : Fin 3)
    (hk : k = 0 ∨ k = 2) (t : ℝ) :
    π * ε * fluxKernel k (atMeridian ε W p - spin (π*t) (atMeridian ε W q)) =
      Dust.Finite.component ε (radiusAt ε W q) (if k=0 then 1 else 0)
        (if k=2 then 1 else 0) ((deform W p).1 - (deform W q).1)
        ((deform W p).2 - (deform W q).2) t := by
  let d := atMeridian ε W p - spin (π*t) (atMeridian ε W q)
  have hc : chord t = (1-cos (π*t))/2 := by
    unfold chord
    have h := Real.cos_two_mul' (π/2*t)
    rw [show 2 * (π/2*t) = π*t by ring] at h
    linarith [Real.sin_sq_add_cos_sq (π/2*t)]
  have hs : sep ε (radiusAt ε W q) ((deform W p).1 - (deform W q).1)
      ((deform W p).2 - (deform W q).2) t = radial d ^ 2 := by
    unfold radial
    rw [sq_sqrt (by unfold radiusSq; positivity)]
    simp [d,radiusSq,Dust.xy,atMeridian,spin,rotation,sep,radiusAt,hc,mul_pow,Real.sin_sq]
    ring
  rw [component,hs,sqrt_sq (radius_nn d),fluxKernel,← mul_div_assoc]
  change π * ε * d k / radial d ^ 3 = _
  rw [pow_succ]
  congr 2
  rcases hk with rfl|rfl <;>
    simp [d,atMeridian,spin,rotation,Dust.xy,radiusAt,hc] <;> ring

end Dust.Spectral
