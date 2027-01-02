import Ring.LapInduction
import Ring.GraphVelocity
import Ring.TrialTube
noncomputable section
open Dust.Finite Dust.Clock Dust.Spin Real Set Filter Topology
open scoped ContDiff
namespace Dust.Spectral
variable {r : ℝ} {U : XY → XY}
set_option maxHeartbeats 650000

private theorem plane_rotations {h : 1 < r} {f : XY → ℝ} (hv : PlaneValue h f) :
    ∃ A : ℝ → realPlane h, Continuous A ∧ ∀ t x,
      realAt h (Finite.xy.symm x) (A t).val = f (turnXY t x) := by
  obtain ⟨v,hv⟩ := hv
  have hreal (t : ℝ) : planeTurn (turnIsometry t) v ∈ realPlane h := by
    intro p
    rw [planeTurn_apply]
    simpa using congrArg Complex.im (hv (Finite.xy (turnIsometry t p)))
  let A := fun t => (⟨_,hreal t⟩ : realPlane h)
  refine ⟨A,?_,?_⟩
  · let L := fun p => (realAt h p).comp (realPlane h).subtypeL
    apply weak_orbit L
    · intro w hw
      apply Subtype.ext
      apply sobolevEmbed_injective h
      change sobolevEmbed h w.val = sobolevEmbed h 0
      rw [map_zero]
      apply BoundedContinuousFunction.ext
      intro p
      exact Complex.ext (hw p) (w.property p)
    · intro t
      change ‖planeTurn (turnIsometry t) v‖ = ‖planeTurn (turnIsometry 0) v‖
      rw [planeTurn_norm,planeTurn_norm]
    · intro p
      change Continuous fun t => (sobolevEmbed h (planeTurn (turnIsometry t) v) p).re
      simp_rw [planeTurn_apply]
      exact Complex.continuous_re.comp
        ((sobolevEmbed h v).continuous.comp (turnIsometry_continuous p))
  · intro t x
    change (sobolevEmbed h (planeTurn (turnIsometry t) v) (Finite.xy.symm x)).re = _
    have he : turnIsometry t (Finite.xy.symm x) = Finite.xy.symm (turnXY t x) := by
      apply Finite.xy.injective
      rw [xy_turnIsometry,Finite.xy.apply_symm_apply,Finite.xy.apply_symm_apply]
    rw [planeTurn_apply,he,hv,Complex.ofReal_re]

private theorem turn_orbit_deriv {f : XY → ℝ} (hf : ContDiff ℝ 1 f) (x : XY) (t : ℝ) :
    HasDerivAt (fun θ => f (turnXY θ x)) (turnD f (turnXY t x)) t := by
  have ht : HasDerivAt (fun θ => turnXY θ x) (-(turnXY t x).2,(turnXY t x).1) t := by
    have h₁ := ((hasDerivAt_cos t).const_mul x.1).sub ((hasDerivAt_sin t).const_mul x.2)
    have h₂ := ((hasDerivAt_sin t).const_mul x.1).add ((hasDerivAt_cos t).const_mul x.2)
    convert h₁.prodMk h₂ using 1 <;>
      ext <;> simp [turnXY] <;> ring
  exact (hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t ht

/-- Integrating the rotated acceleration over a full turn preserves Sobolev order. -/
theorem plane_turn_first {h : 1 < r} {f : XY → ℝ} (hf : ContDiff ℝ 2 f)
    (ha : PlaneValue h (turnD (turnD f))) : PlaneValue h (turnD f) := by
  obtain ⟨A,hA,hv⟩ := plane_rotations ha
  let B := fun t : ℝ => t • A t
  have hb : Continuous B := continuous_id.smul hA
  let w : realPlane h := (2*π)⁻¹ • (∫ θ in (0:ℝ)..2*π, B θ)
  refine ⟨w.val,fun x => Complex.ext ?_ (by simpa using w.property (Finite.xy.symm x))⟩
  let ev := (realAt h (Finite.xy.symm x)).comp (realPlane h).subtypeL
  change ev w = turnD f x
  let F := fun θ => θ * turnD f (turnXY θ x) - f (turnXY θ x)
  have hd (θ : ℝ) : HasDerivAt F (ev (B θ)) θ := by
    have h₁ := turn_orbit_deriv (hf.of_le (by norm_num)) x θ
    have h₂ := turn_orbit_deriv (turnD_c1 hf) x θ
    rw [show B θ = θ • A θ from rfl,map_smul,smul_eq_mul]
    change HasDerivAt F (θ * realAt h (Finite.xy.symm x) (A θ).val) θ
    rw [hv]
    convert (((hasDerivAt_id' θ).mul h₂).sub h₁) using 1
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 2*π)
    (fun t _ => hd t) ((ev.continuous.comp hb).intervalIntegrable _ _)
  unfold w
  rw [map_smul,← ev.intervalIntegral_comp_comm (hb.intervalIntegrable _ _),hi,smul_eq_mul]
  have h₀ : turnXY 0 x = x := by simp [turnXY]
  have hπ : turnXY (2*π) x = x := by simp [turnXY]
  simp only [F,h₀,hπ,zero_mul]
  field_simp
  ring

theorem angular_order (hr : 3 < r) (hu : MotionOrder r U) :
    PlanePair (show 1 < r by linarith) (velocity U) := by
  obtain ⟨h,hp,hq⟩ := hu
  have hf : ContDiff ℝ 2 U := plane_pair_finite hp 2 (by norm_num; linarith)
  rw [arcSecond_turn hf] at hq
  exact ⟨plane_turn_first hf.fst hq.1,plane_turn_first hf.snd hq.2⟩


private theorem velocity_scale {h : 1 < r} {f g c : XY → ℝ} (hf : PlaneValue h f)
    (hg : ContDiff ℝ ∞ g) (hc : ContDiff ℝ ∞ c) (hk : HasCompactSupport c) :
    PlaneValue h (fun x => c x * (g x + f x)) := by
  obtain ⟨v,hv⟩ := hf
  obtain ⟨a,ha⟩ := plane_smooth h hc hk
  obtain ⟨b,hb⟩ := plane_smooth h (hc.mul hg) hk.mul_right
  refine ⟨b + strongMul h a v,fun x => ?_⟩
  simp only [map_add,add_apply,strongMul_apply,ha,hv,hb,mul_add,Complex.ofReal_add,
    Complex.ofReal_mul]

/-- The physical section velocity has a compactly supported extension
of the same Sobolev order on a neighborhood of the entire closed disk. -/
theorem velocity_order (hr : 3 < r) (hu : MotionOrder r U) :
    ∃ V : XY → XY, PlanePair (show 1 < r by linarith) V ∧ HasCompactSupport V ∧
      ∀ x ∈ closedRegion 2, V =ᶠ[𝓝 x] sectionVelocity U := by
  let c := fun x => diskCutoff x * √(speedSq x)
  have hc : ContDiff ℝ ∞ c :=
    diskCutoff_smooth.mul (speed_smooth.sqrt fun x => (clock_positive x).ne')
  have hk : HasCompactSupport c := diskCutoff_compact.mul_right
  let v := fun x : XY => (-x.2,x.1)
  let V := fun x => c x • (v x + velocity U x)
  have ha := angular_order hr hu
  refine ⟨V,⟨velocity_scale ha.1 contDiff_snd.neg hc hk,
    velocity_scale ha.2 contDiff_fst hc hk⟩,?_,?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact hk.isCompact
    intro x hx
    apply subset_tsupport c
    intro he
    exact hx (by simp [V,he])
  obtain ⟨_,hp,_⟩ := hu
  have hf : ContDiff ℝ 2 U := plane_pair_finite hp 2 (by norm_num; linarith)
  intro x hx
  change x.1^2+x.2^2 ≤ (2:ℝ)^2 at hx
  have ht : Continuous (fun p : XY => p.1^2+p.2^2) := by fun_prop
  filter_upwards [ht.continuousAt.eventually
    (gt_mem_nhds (show x.1^2+x.2^2 < 5 by linarith))] with p hq
  have ho : diskCutoff p = 1 := smoothTransition.one_of_one_le (by linarith)
  have hd := (hf.differentiable (by norm_num) p).hasFDerivAt
  have hv : velocity U p = fderiv ℝ U p (v p) := by
    unfold velocity turnD
    rw [hd.fst.fderiv,hd.snd.fderiv]
    rfl
  change c p • (v p + velocity U p) = √(speedSq p) • fderiv ℝ (fun y => id y + U y) p (v p)
  rw [hv,fderiv_fun_add differentiableAt_id hd.differentiableAt]
  simp [c,ho]

end Dust.Spectral
