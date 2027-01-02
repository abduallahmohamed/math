import Ring.GraphTurnD
import Ring.LapSmooth

noncomputable section
open Dust.Clock Dust.Finite Dust.Spin Real Set
namespace Dust.Spectral
variable {a : ℝ}
set_option maxHeartbeats 800000

private theorem weighted_turn_cont (h : 1 < a) (v : DiskH h) :
    Continuous (fun θ : ℝ => θ • diskTurn h θ v) :=
  continuous_id.smul (diskTurn_continuous h v)

/-- The angular primitive on a full period. The norm bound follows from the
isometry of each rotation on the disk. -/
def diskPrimitive (h : 1 < a) : DiskH h →L[ℝ] DiskH h :=
  let L : DiskH h →ₗ[ℝ] DiskH h := {
    toFun v := (2*π)⁻¹ • (∫ θ in (0:ℝ)..2*π, θ • diskTurn h θ v)
    map_add' := by
      intro v w
      simp only [map_add,smul_add]
      rw [intervalIntegral.integral_add ((weighted_turn_cont h v).intervalIntegrable _ _)
        ((weighted_turn_cont h w).intervalIntegrable _ _),smul_add]
    map_smul' := by
      intro c v
      simp only [map_smul, RingHom.id_apply]
      simp_rw [smul_comm _ c]
      rw [intervalIntegral.integral_smul,smul_comm] }
  L.mkContinuous (2*π) (by
    intro v
    change ‖(2*π)⁻¹ • (∫ θ in (0:ℝ)..2*π, θ • diskTurn h θ v)‖ ≤ _
    have hπ : 0 < 2*π := by positivity
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hπ,inv_mul_le_iff₀ hπ]
    have hb (θ : ℝ) (hθ : θ ∈ uIoc 0 (2*π)) :
        ‖θ • diskTurn h θ v‖ ≤ 2*π * ‖v‖ := by
      rw [uIoc_of_le hπ.le] at hθ
      rw [norm_smul,diskTurn_norm,Real.norm_of_nonneg hθ.1.le]
      exact mul_le_mul_of_nonneg_right hθ.2 (norm_nonneg _)
    have H := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rwa [sub_zero,abs_of_pos hπ,mul_comm (2*π * ‖v‖)] at H)

private theorem turn_orbit_deriv {f : XY → ℝ} (hf : ContDiff ℝ 1 f) (x : XY) (t : ℝ) :
    HasDerivAt (fun θ => f (turnXY θ x)) (turnD f (turnXY t x)) t := by
  have ht : HasDerivAt (fun θ => turnXY θ x) (-(turnXY t x).2,(turnXY t x).1) t := by
    have h₁ := ((hasDerivAt_cos t).const_mul x.1).sub ((hasDerivAt_sin t).const_mul x.2)
    have h₂ := ((hasDerivAt_sin t).const_mul x.1).add ((hasDerivAt_cos t).const_mul x.2)
    convert h₁.prodMk h₂ using 1 <;>
      ext <;> simp [turnXY] <;> ring
  exact (hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t ht

private theorem diskPrimitive_value (h : 1 < a) (v : DiskH h) {f : XY → ℝ}
    (hf : ContDiff ℝ 2 f)
    (hv : ∀ y ∈ closedRegion 2, turnD (turnD f) y = diskValue h v y)
    (x : XY) (hx : x ∈ closedRegion 2) :
    diskValue h (diskPrimitive h v) x = turnD f x := by
  let ev := (realAt h (Finite.xy.symm x)).comp (extendH h)
  let F := fun θ => θ * turnD f (turnXY θ x) - f (turnXY θ x)
  have hd (θ : ℝ) : HasDerivAt F (ev (θ • diskTurn h θ v)) θ := by
    have h₁ := turn_orbit_deriv (hf.of_le (by norm_num)) x θ
    have h₂ := turn_orbit_deriv (turnD_c1 hf) x θ
    rw [map_smul,smul_eq_mul]
    change HasDerivAt F (θ * diskValue h (diskTurn h θ v) x) θ
    rw [diskTurn_value h θ v x hx,← hv _ (diskTurn_inside θ hx)]
    convert (((hasDerivAt_id' θ).mul h₂).sub h₁) using 1
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 2*π)
    (fun t _ => hd t) ((ev.continuous.comp (weighted_turn_cont h v)).intervalIntegrable _ _)
  change ev ((2*π)⁻¹ • (∫ θ in (0:ℝ)..2*π, θ • diskTurn h θ v)) = _
  rw [map_smul,← ev.intervalIntegral_comp_comm ((weighted_turn_cont h v).intervalIntegrable _ _),
    hi,smul_eq_mul]
  have h₀ : turnXY 0 x = x := by simp [turnXY]
  have hπ : turnXY (2*π) x = x := by simp [turnXY]
  simp only [F,h₀,hπ,zero_mul]
  field_simp
  ring

/-- Recover the first angular derivative at the original Sobolev order from
the acceleration coordinate of the motion graph. -/
def graphVelocity (h : 1 < a) : motionGraph h →L[ℝ] DiskVector h :=
  ((diskPrimitive h).prodMap (diskPrimitive h)).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (motionGraph h).subtypeL)

theorem graphVelocity_value (ha : 1 < a-2) (z : motionGraph (show 1 < a by linarith))
    (x : XY) (hx : x ∈ closedRegion 2) :
    vectorValue _ (graphVelocity _ z) x = velocity (vectorValue _ z.val.1) x := by
  exact Prod.ext
    (diskPrimitive_value _ z.val.2.1 (disk_c2 ha z.val.1.1)
      (fun y hy => congrArg Prod.fst (graph_turnD_components ha z y hy)) x hx)
    (diskPrimitive_value _ z.val.2.2 (disk_c2 ha z.val.1.2)
      (fun y hy => congrArg Prod.snd (graph_turnD_components ha z y hy)) x hx)

end Dust.Spectral
