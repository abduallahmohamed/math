import Ring.ContinuousRead

noncomputable section
open MeasureTheory FourierTransform
open scoped InnerProductSpace
namespace Dust.Spectral
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

def shiftPhase (v u : Plane) : ℂ := Real.fourierChar ⟪u, v⟫_ℝ

lemma shiftPhase_cont (v : Plane) : Continuous (shiftPhase v) :=
  (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)).subtypeVal

@[simp] lemma shiftPhase_norm (v u : Plane) : ‖shiftPhase v u‖ = 1 := by simp [shiftPhase]

private lemma phase_mem (v : Plane) (x : Coeff) :
    MemLp (fun u => shiftPhase v u * x u) 2 volume :=
  (Lp.memLp x).of_le
    ((shiftPhase_cont v).aestronglyMeasurable.mul (Lp.memLp x).aestronglyMeasurable)
    (.of_forall fun u => by simp)

private def phaseLin (v : Plane) : Coeff →ₗ[ℝ] Coeff where
  toFun x := (phase_mem v x).toLp _
  map_add' x y := by
    apply Lp.ext
    filter_upwards [(phase_mem v (x+y)).coeFn_toLp, Lp.coeFn_add x y,
      Lp.coeFn_add ((phase_mem v x).toLp _) ((phase_mem v y).toLp _),
      (phase_mem v x).coeFn_toLp, (phase_mem v y).coeFn_toLp] with u h1 h2 h3 h4 h5
    simp only [h1,h2,h3,Pi.add_apply,h4,h5,mul_add]
  map_smul' c x := by
    apply Lp.ext
    filter_upwards [(phase_mem v (c • x)).coeFn_toLp,Lp.coeFn_smul c x,
      Lp.coeFn_smul c ((phase_mem v x).toLp _),(phase_mem v x).coeFn_toLp] with u h1 h2 h3 h4
    simp only [RingHom.id_apply,h1,h2,h3,Pi.smul_apply,h4,mul_smul_comm]

private lemma phase_ae (v : Plane) (x : Coeff) :
    (phaseLin v x : Plane → ℂ) =ᵐ[volume] fun u => shiftPhase v u * x u :=
  (phase_mem v x).coeFn_toLp

private lemma phase_norm (v : Plane) (x : Coeff) : ‖phaseLin v x‖ = ‖x‖ := by
  apply le_antisymm <;> apply Lp.norm_le_norm_of_ae_le <;>
    filter_upwards [phase_ae v x] with u hu <;> simp [hu]

private theorem phase_strong (x : Coeff) : Continuous (fun v => phaseLin v x) := by
  rw [continuous_iff_continuousAt]
  intro q
  have hw : Continuous (fun v => ⟪phaseLin v x,phaseLin q x⟫_ℝ) := by
    let F := fun v u => ⟪shiftPhase v u * x u, shiftPhase q u * x u⟫_ℝ
    have he (v : Plane) : ⟪phaseLin v x,phaseLin q x⟫_ℝ = ∫ u, F v u := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [phase_ae v x,phase_ae q x] with u hv hq
      simp only [hv,hq,F]
    simp_rw [he]
    apply continuous_of_dominated _ _ ((memLp_two_iff_integrable_sq_norm
      (Lp.memLp x).aestronglyMeasurable).mp (Lp.memLp x))
    · filter_upwards with u
      have hc : Continuous (fun v => shiftPhase v u) :=
        (Real.continuous_fourierChar.comp (continuous_const.inner continuous_id)).subtypeVal
      exact (hc.mul continuous_const).inner continuous_const
    · intro v
      exact (phase_mem v x).aestronglyMeasurable.inner (phase_mem q x).aestronglyMeasurable
    · intro v
      filter_upwards with u
      exact (norm_inner_le_norm _ _).trans (by simp [sq])
  have hd : Continuous (fun p => ‖phaseLin p x - phaseLin q x‖) := by
    have he (p : Plane) : ‖phaseLin p x - phaseLin q x‖ =
        Real.sqrt (‖x‖^2 - 2*⟪phaseLin p x,phaseLin q x⟫_ℝ + ‖x‖^2) := by
      have h := norm_sub_sq_real (phaseLin p x) (phaseLin q x)
      rw [phase_norm,phase_norm] at h
      rw [← h,Real.sqrt_sq (norm_nonneg _)]
    simp_rw [he]
    exact Real.continuous_sqrt.comp ((continuous_const.sub
      (continuous_const.mul hw)).add continuous_const)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa using hd.continuousAt (x := q) |>.tendsto

/-- Translation of the plane acts by the same isometry on every Hˢ coordinate. -/
def planeShift (v : Plane) : Coeff →L[ℝ] Coeff :=
  let U : Coeff →L[ℝ] Coeff :=
    (phaseLin v).mkContinuous 1 (fun x => by simp [phase_norm])
  ((fourierInvCLM ℂ Coeff).restrictScalars ℝ).comp
    (U.comp ((fourierCLM ℂ Coeff).restrictScalars ℝ))

theorem planeShift_freq (v : Plane) (x : Coeff) :
    (𝓕 (planeShift v x) : Coeff) =ᵐ[volume] fun u => shiftPhase v u * (𝓕 x : Coeff) u := by
  rw [show 𝓕 (planeShift v x) = phaseLin v (𝓕 x) from fourier_fourierInv_eq _]
  exact phase_ae v _

theorem planeShift_norm (v : Plane) (x : Coeff) : ‖planeShift v x‖ = ‖x‖ := by
  rw [← Lp.norm_fourier_eq (planeShift v x),
    show 𝓕 (planeShift v x) = phaseLin v (𝓕 x) from fourier_fourierInv_eq _,
    phase_norm,Lp.norm_fourier_eq]

theorem planeShift_strong (x : Coeff) : Continuous (fun v => planeShift v x) :=
  (fourierInvCLM ℂ Coeff).continuous.comp (phase_strong (𝓕 x))

theorem planeShift_apply {s : ℝ} (h : 1 < s) (v : Plane) (x : Coeff) (p : Plane) :
    sobolevEmbed h (planeShift v x) p = sobolevEmbed h x (p+v) := by
  obtain ⟨a,ha,hx,_⟩ := embed_witness h x
  let b := fun u => shiftPhase v u * a u
  have hb : Integrable b := ha.bdd_mul (shiftPhase_cont v).aestronglyMeasurable
    (.of_forall fun u => (shiftPhase_norm v u).le)
  have ht : 𝓕 (represent s (planeShift v x)) = freqField hb := by
    apply (represent_freq_iff s _ hb).mpr
    filter_upwards [planeShift_freq v x,(represent_freq_iff s x ha).mp hx] with u hu hv
    simp only [hu,hv,b,Complex.real_smul]
    ring
  rw [embed_of_frequency h _ hb ht,embed_of_frequency h _ ha hx,
    Real.fourierInv_eq,Real.fourierInv_eq]
  apply integral_congr_ae
  filter_upwards with u
  change shiftPhase p u * (shiftPhase v u * a u) = shiftPhase (p+v) u * a u
  simp [shiftPhase,inner_add_right,AddChar.map_add_eq_mul,mul_assoc]

end Dust.Spectral
