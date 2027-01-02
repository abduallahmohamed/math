import Ring.MovingLocal

noncomputable section
open MeasureTheory Filter Topology
open scoped ContDiff BoundedContinuousFunction
namespace Dust.Spectral
set_option maxHeartbeats 1000000

theorem unweight_two_mem : MemLp (unweight 2) 2 (volume : Measure Space) := by
  apply (memLp_two_iff_integrable_sq_norm (unweight 2).continuous.aestronglyMeasurable).mpr
  change Integrable (fun x : Space => ‖((1 + radial x)^2)⁻¹‖ ^ 2)
  simp only [Real.norm_eq_abs,sq_abs,← inv_pow,← pow_mul]
  exact radial_decay

/-- The gradient weight decays fast enough for global L² in three dimensions. -/
theorem unweight_two_linear :
    ∃ T : spatialAmp →L[ℝ] Lp ℝ 2 (volume : Measure Space),
      ∀ b, T b =ᵐ[volume] fun x => unweight 2 x * b x := by
  let f := fun (b : spatialAmp) (x : Space) => unweight 2 x * b x
  have h (b : spatialAmp) (x : Space) : ‖f b x‖ ≤ ‖‖b‖ * unweight 2 x‖ := by
    unfold f
    rw [norm_mul,norm_mul,norm_norm,mul_comm]
    exact mul_le_mul_of_nonneg_right (b.norm_coe_le_norm x) (norm_nonneg _)
  have hm (b : spatialAmp) : MemLp (f b) 2 volume :=
    (unweight_two_mem.const_mul ‖b‖).of_le
      ((unweight 2).continuous.mul b.continuous).aestronglyMeasurable
      (Eventually.of_forall (h b))
  let A : spatialAmp →ₗ[ℝ] Lp ℝ 2 (volume : Measure Space) := {
    toFun := fun b => (hm b).toLp _
    map_add' := by
      intro b c
      apply Lp.ext
      filter_upwards [(hm (b+c)).coeFn_toLp,Lp.coeFn_add ((hm b).toLp _) ((hm c).toLp _),
        (hm b).coeFn_toLp,(hm c).coeFn_toLp] with x hx he hb hc
      rw [hx,he,Pi.add_apply,hb,hc]
      simp [f,mul_add]
    map_smul' := by
      intro c b
      apply Lp.ext
      filter_upwards [(hm (c • b)).coeFn_toLp,Lp.coeFn_smul c ((hm b).toLp _),
        (hm b).coeFn_toLp] with x hx he hb
      rw [hx,RingHom.id_apply,he,Pi.smul_apply,hb]
      simp [f,mul_left_comm]
  }
  let w := unweight_two_mem.toLp _
  have ha (b : spatialAmp) : ‖A b‖ ≤ ‖w‖ * ‖b‖ := by
    have he : ‖A b‖ ≤ ‖‖b‖ • w‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [(hm b).coeFn_toLp,Lp.coeFn_smul ‖b‖ w,unweight_two_mem.coeFn_toLp]
        with x hb hs hw
      change ‖(hm b).toLp _ x‖ ≤ _
      rw [hb,hs,Pi.smul_apply]
      unfold w
      rw [hw]
      exact h b x
    rwa [norm_smul,norm_norm,mul_comm] at he
  exact ⟨A.mkContinuous _ ha,fun b => (hm b).coeFn_toLp⟩

def unweightTwo : spatialAmp →L[ℝ] Lp ℝ 2 (volume : Measure Space) :=
  unweight_two_linear.choose

theorem unweightTwo_ae (b : spatialAmp) :
    unweightTwo b =ᵐ[volume] fun x => unweight 2 x * b x :=
  unweight_two_linear.choose_spec b

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : SpaceChange E)

def globalGradient (k : Fin 3) (p : E × spatialAmp) : Lp ℝ 2 (volume : Measure Space) :=
  unweightTwo (movingGradient L k p)

theorem globalGradient_smooth (k : Fin 3) (b : spatialAmp) :
    ContDiffAt ℝ ∞ (globalGradient L k) (0,b) :=
  unweightTwo.contDiff.contDiffAt.comp (0,b) (movingGradient_smooth L k b)

theorem globalGradient_physical :
    ∀ᶠ v in 𝓝 (0:E), ∀ (b : spatialAmp) (k : Fin 3), globalGradient L k (v,b) =ᵐ[volume]
      partialD k.succ (physicalNewton (movingDensity L v b)) ∘ movedPoint L v := by
  filter_upwards [moving_physical L] with v h
  intro b k
  refine (unweightTwo_ae _).trans (Eventually.of_forall ?_)
  intro x
  dsimp only [Function.comp_apply]
  rw [((h b).2 x).2 k]
  exact unweight_cancel 2 x _

end Dust.Spectral
