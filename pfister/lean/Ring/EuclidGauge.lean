import Ring.GaugeFlux

noncomputable section
open scoped ContDiff Matrix
namespace Dust.Spectral
variable {C : Index → Space → ℝ}

theorem euclid_cont (hc : ∀ b, Continuous (C b)) : Continuous (asEuclid C) := by
  exact (PiLp.continuous_toLp 2 (fun _ : Index => ℝ)).comp
    (continuous_pi fun b => (hc b).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)))

theorem euclid_deriv (hc : ∀ b, ContDiff ℝ ∞ (C b)) (i : Fin 3) (x : Dust.Gauge.Space) :
    HasLineDerivAt ℝ (asEuclid C) (asEuclid (spaceGrad C i) x) x (Dust.Gauge.e i) := by
  have hi : WithLp.ofLp (Dust.Gauge.e i) = spacePart (basis i.succ) := by
    funext j
    simp [Dust.Gauge.e,EuclideanSpace.single,PiLp.single_apply,spacePart,basis,Pi.single_apply]
  have h : HasDerivAt (fun t : ℝ => fun b => C b (WithLp.ofLp (x + t • Dust.Gauge.e i)))
      (fun b => spaceGrad C i b (WithLp.ofLp x)) 0 := by
    apply hasDerivAt_pi.mpr
    intro b
    simp only [WithLp.ofLp_add,WithLp.ofLp_smul,hi]
    exact ((hc b).differentiable (by simp) (WithLp.ofLp x)).hasFDerivAt.hasLineDerivAt
      (spacePart (basis i.succ))
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Index => ℝ)).symm.toContinuousLinearMap
  exact L.hasFDerivAt.comp_hasDerivAt 0 h

theorem gauge_from_euclid {F : Dust.Fields} (hinv : ∀ x, F.g x * F.gi x = 1)
    (hz : asEuclid F.gaugeCovector = 0) : F.contracted = 0 := by
  funext b x
  let v : Vec := fun a => F.contracted a x
  have hv : F.g x *ᵥ v = 0 :=
    congrArg WithLp.ofLp (congrFun hz (WithLp.toLp 2 x))
  have he : F.gi x * F.g x = 1 := mul_eq_one_comm.mp (hinv x)
  have h : v = 0 := by
    calc
      v = F.gi x *ᵥ F.g x *ᵥ v := by rw [Matrix.mulVec_mulVec,he,Matrix.one_mulVec]
      _ = 0 := by rw [hv,Matrix.mulVec_zero]
  exact congrFun h b

end Dust.Spectral
