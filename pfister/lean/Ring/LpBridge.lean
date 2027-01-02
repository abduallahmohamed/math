import Ring.UniformIntegral
import Ring.Remainder

noncomputable section
open Set Metric MeasureTheory Filter Topology
namespace Dust.Force

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {R C : ℝ} {x : P}
    {K D : P → DiskKernel}

/-- Realize an off-diagonal linear kernel as a bounded linear map into L². -/
theorem disk_linear (hc : 0 ≤ C)
    (hd : ∀ h, StronglyMeasurable (Function.uncurry (D h)))
    (hb : ∀ h, BoundedDisk R (C * ‖h‖) (D h))
    (ha : ∀ p ∈ ball 0 R, ∀ q ∈ ball 0 R, q ≠ p → ∀ h k, D (h+k) p q = D h p q + D k p q)
    (hs : ∀ p ∈ ball 0 R, ∀ q ∈ ball 0 R, q ≠ p → ∀ (c : ℝ) h, D (c • h) p q = c * D h p q) :
    ∃ A : P →L[ℝ] Lp ℝ 2 (diskMeasure R),
      ∀ h, ∀ᵐ p ∂diskMeasure R, A h p = ∫ q in ball 0 R, D h p q := by
  let : IsFiniteMeasure (diskMeasure R) := by
    constructor
    rw [diskMeasure, Measure.restrict_apply_univ]
    exact measure_ball_lt_top
  have hB : 0 ≤ budget R := integral_nonneg (fun x => envelope_nonneg x)
  have mem : ∀ᵐ p ∂diskMeasure R, p ∈ ball 0 R := ae_restrict_mem measurableSet_ball
  let g (h : P) (p : Plane) := ∫ q in ball 0 R, D h p q
  have gm (h : P) : MemLp (g h) 2 (diskMeasure R) :=
    dominated_force_L2 (hd h) (by positivity) (hb h)
  have gi (h : P) (p : Plane) (hp : p ∈ ball 0 R) :=
    dominated_force (hd h) (by positivity) (hb h) hp
  let A : P →ₗ[ℝ] Lp ℝ 2 (diskMeasure R) := {
    toFun := fun h => (gm h).toLp _
    map_add' := by
      intro h k
      apply Lp.ext
      filter_upwards [mem, (gm (h+k)).coeFn_toLp, Lp.coeFn_add ((gm h).toLp _) ((gm k).toLp _),
        (gm h).coeFn_toLp, (gm k).coeFn_toLp] with p hp e₁ e₂ e₃ e₄
      rw [e₁, e₂, Pi.add_apply, e₃, e₄]
      unfold g
      rw [← integral_add (gi h p hp).1 (gi k p hp).1]
      apply integral_congr_ae
      filter_upwards [mem, Measure.ae_ne _ p] with q hq hne
      exact ha p hp q hq hne h k
    map_smul' := by
      intro c h
      apply Lp.ext
      filter_upwards [mem, (gm (c • h)).coeFn_toLp, Lp.coeFn_smul c ((gm h).toLp _),
        (gm h).coeFn_toLp] with p hp e₁ e₂ e₃
      rw [e₁, RingHom.id_apply, e₂, Pi.smul_apply, e₃, smul_eq_mul]
      unfold g
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [mem, Measure.ae_ne _ p] with q hq hne
      exact hs p hp q hq hne c h
    }
  let M := (measureUnivNNReal (diskMeasure R) : ℝ) ^ (2 : ENNReal).toReal⁻¹
  have hA (h : P) : ‖A h‖ ≤ M * (C * budget R) * ‖h‖ := by
    have hh : ∀ᵐ p ∂diskMeasure R, ‖A h p‖ ≤ C * ‖h‖ * budget R := by
      filter_upwards [mem, (gm h).coeFn_toLp] with p hp e
      exact e.symm ▸ (gi h p hp).2
    exact (Lp.norm_le_of_ae_bound (by positivity) hh).trans (le_of_eq (by unfold M; ring))
  exact ⟨A.mkContinuous _ hA, fun h => (gm h).coeFn_toLp⟩

/-- A uniform mean-square remainder produces a Fréchet derivative.
The chosen representative of the field matters only near the base point. -/
theorem disk_frechet (hc : 0 ≤ C)
    (hk : ∀ᶠ y in 𝓝 x, (∀ p ∈ ball 0 R, Integrable (K y p) (diskMeasure R)) ∧
      MemLp (fun p => ∫ q in ball 0 R, K y p q) 2 (diskMeasure R))
    (hd : ∀ h, StronglyMeasurable (Function.uncurry (D h)))
    (hb : ∀ h, BoundedDisk R (C * ‖h‖) (D h))
    (ha : ∀ p ∈ ball 0 R, ∀ q ∈ ball 0 R, q ≠ p → ∀ h k, D (h+k) p q = D h p q + D k p q)
    (hs : ∀ p ∈ ball 0 R, ∀ q ∈ ball 0 R, q ≠ p → ∀ (c : ℝ) h, D (c • h) p q = c * D h p q)
    (ht : Tendsto (fun h => squaredError R (fun p q => (K (x+h) p q - K x p q)/‖h‖)
      (fun p q => D h p q /‖h‖)) (𝓝[≠] 0) (𝓝 0)) :
    ∃ (F : P → Lp ℝ 2 (diskMeasure R)) (A : P →L[ℝ] Lp ℝ 2 (diskMeasure R)),
      (∀ᶠ y in 𝓝 x, ∀ᵐ p ∂diskMeasure R, F y p = ∫ q in ball 0 R, K y p q) ∧
      (∀ h, ∀ᵐ p ∂diskMeasure R, A h p = ∫ q in ball 0 R, D h p q) ∧ HasFDerivAt F A x := by
  classical
  obtain ⟨A,hA⟩ := disk_linear hc hd hb ha hs
  let f (y : P) (p : Plane) := ∫ q in ball 0 R, K y p q
  let F (y : P) : Lp ℝ 2 (diskMeasure R) :=
    if h : MemLp (f y) 2 (diskMeasure R) then h.toLp _ else 0
  have hf : ∀ᶠ y in 𝓝 x, ∀ᵐ p ∂diskMeasure R, F y p = f y p := by
    filter_upwards [hk] with y hy
    have h : MemLp (f y) 2 (diskMeasure R) := hy.2
    simp only [F, dite_eq_left h]
    exact h.coeFn_toLp
  refine ⟨F, A, hf, hA, ?_⟩
  let e (h : P) := ‖h‖⁻¹ * ‖F (x+h) - F x - A h‖
  have lim : Tendsto e (𝓝 0) (𝓝 0) := by
    rw [← nhdsNE_sup_pure (0 : P), tendsto_sup]
    refine ⟨?_, by simpa [e] using tendsto_pure_nhds e 0⟩
    have hsqrt := ht.sqrt
    rw [Real.sqrt_zero] at hsqrt
    have hshift : Tendsto (fun h : P => x + h) (𝓝[≠] 0) (𝓝 x) := by
      simpa using (tendsto_id (α := P) (x := 𝓝 0)).const_add x |>.mono_left
        (nhdsWithin_le_nhds (s := ({0} : Set P)ᶜ))
    apply hsqrt.congr'
    filter_upwards [hshift.eventually hf, hshift.eventually hk] with h hf' hk'
    let d := F (x+h) - F x - A h
    have eq : squaredError R (fun p q => (K (x+h) p q - K x p q)/‖h‖)
        (fun p q => D h p q /‖h‖) = ‖‖h‖⁻¹ • d‖^2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      apply integral_congr_ae
      have mem : ∀ᵐ p ∂diskMeasure R, p ∈ ball 0 R := ae_restrict_mem measurableSet_ball
      filter_upwards [mem, Lp.coeFn_smul ‖h‖⁻¹ d, Lp.coeFn_sub (F (x+h) - F x) (A h),
        Lp.coeFn_sub (F (x+h)) (F x), hf', hf.self_of_nhds, hA h] with p hp e₁ e₂ e₃ e₄ e₅ e₆
      rw [real_inner_self_eq_norm_sq, e₁, Pi.smul_apply, smul_eq_mul]
      unfold d
      rw [e₂, Pi.sub_apply, e₃, Pi.sub_apply, e₄, e₅, e₆]
      unfold fieldError f
      rw [integral_div, integral_div, integral_sub (hk'.1 p hp) (hk.self_of_nhds.1 p hp)]
      simp only [div_eq_mul_inv, mul_sub, mul_comm]
    rw [eq, Real.sqrt_sq (norm_nonneg _), norm_smul, Real.norm_of_nonneg (by positivity)]
  rw [hasFDerivAt_iff_tendsto]
  have sub : Tendsto (fun y => y - x) (𝓝 x) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 x)).sub_const x
  simpa [Function.comp_def, e] using lim.comp sub

end Dust.Force
#print axioms Dust.Force.disk_frechet
