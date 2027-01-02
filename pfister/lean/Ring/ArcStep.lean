import Ring.ArcRadial

open Real Set
namespace Dust.Spectral

/-- Integrate the orbit after an affine time change, including backward
and stationary steps. No division by the step size is needed. -/
theorem arc_step {J : ArcPath →L[ℝ] ArcPath}
    (hj : ∀ (f : ArcPath) (s : ArcTime), (J f) s = ∫ v in (0:ℝ)..s.val, pathExtend f v)
    (F H : ℝ → OrbitState) (hd : ∀ v, HasDerivAt F (H v) v)
    (θ d : ℝ) (f g : ArcPath) (hf : ∀ s : ArcTime, f s = F (θ + d*s.val))
    (hg : ∀ s : ArcTime, g s = H (θ + d*s.val)) :
    f = ContinuousMap.const ArcTime (F θ) + d • J g := by
  apply ContinuousMap.ext
  intro s
  change f s = F θ + d • (J g) s
  have hc : Continuous (fun v => d • pathExtend g v) :=
    (continuous_const (y := d)).smul (show Continuous (pathExtend g) from g.continuous.comp continuous_projIcc)
  have he (x : ℝ) (hx : x ∈ uIcc (0:ℝ) s.val) :
      HasDerivAt (fun v => F (θ + d*v)) (d • pathExtend g x) x := by
    rw [uIcc_of_le s.property.1] at hx
    have hy : x ∈ Icc (0:ℝ) π := ⟨hx.1,hx.2.trans s.property.2⟩
    rw [arc_extend_value g ⟨x,hy⟩,hg]
    have h : HasDerivAt (fun v => θ + d*v) d x := by
      simpa only [mul_one] using (((hasDerivAt_id' x).const_mul d).const_add θ)
    exact (hd (θ + d*x)).scomp x h
  rw [hf,hj,← intervalIntegral.integral_smul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt he (hc.intervalIntegrable _ _),mul_zero,add_zero]
  abel

end Dust.Spectral
