import Ring.MovingNewton
import Ring.SphereThree

noncomputable section
namespace Dust.Spectral.Spatial

/-- Rescale weighted amplitudes on a shell. Clamping the radius inside the
inner ball gives a uniform bound on the full space independent of R. -/
theorem shell_amp (q : ℕ) (R : ℝ) (hR : 1 ≤ R) :
    ∃ T : spatialAmp →L[ℝ] spatialAmp, ‖T‖ ≤ 2^q ∧
      ∀ b : spatialAmp, ∀ x : Space, 1/2 ≤ radial x →
        T b x = (R/(1+radial (R • x)))^q * b (R • x) := by
  have hr : 0 < R := by linarith
  let d := fun x : Space => 1 + max (R/2) (radial (R • x))
  have hd (x : Space) : R/2 ≤ d x := by
    unfold d
    linarith [le_max_left (R/2) (radial (R • x))]
  have hp (x : Space) : 0 < d x := by linarith [hd x]
  have hs : Continuous (fun x : Space => R • x) := (continuous_const (y := R)).smul continuous_id
  have hc : Continuous d :=
    continuous_const.add (continuous_const.max (radial_cont.comp hs))
  let f := fun (b : spatialAmp) (x : Space) => (R/d x)^q * b (R • x)
  have hf (b : spatialAmp) : Continuous (f b) :=
    ((continuous_const.div hc (fun x => (hp x).ne')).pow q).mul (b.continuous.comp hs)
  have hu (b : spatialAmp) (x : Space) : ‖f b x‖ ≤ 2^q * ‖b‖ := by
    have hb : R/d x ≤ 2 := (div_le_iff₀ (hp x)).mpr (by linarith [hd x])
    have hn := div_nonneg hr.le (hp x).le
    unfold f
    rw [norm_mul,norm_pow,Real.norm_of_nonneg hn]
    exact mul_le_mul (pow_le_pow_left₀ hn hb q) (b.norm_coe_le_norm _)
      (norm_nonneg _) (by positivity)
  let A : spatialAmp →ₗ[ℝ] spatialAmp :=
    { toFun := fun b => BoundedContinuousFunction.ofNormedAddCommGroup _ (hf b) _ (hu b)
      map_add' := by
        intro b c
        ext x
        change f (b+c) x = f b x + f c x
        simp [f,mul_add]
      map_smul' := by
        intro t b
        ext x
        change f (t • b) x = t * f b x
        simp [f,mul_left_comm] }
  have ha (b : spatialAmp) : ‖A b‖ ≤ 2^q * ‖b‖ :=
    BoundedContinuousFunction.norm_ofNormedAddCommGroup_le (hf b) (by positivity) (hu b)
  refine ⟨A.mkContinuous _ ha,ContinuousLinearMap.opNorm_le_bound _ (by positivity) ha,?_⟩
  intro b x hx
  have hw : R/2 ≤ radial (R • x) := by
    rw [radial_scale,abs_of_pos hr]
    nlinarith
  change f b x = _
  simp only [f,d,max_eq_right hw]

end Dust.Spectral.Spatial
