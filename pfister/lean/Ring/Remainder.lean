import Ring.Force
import Mathlib.Tactic.Module
noncomputable section
open MeasureTheory Metric Set Filter EuclideanGeometry
open scoped Topology RealInnerProductSpace
namespace Dust.Force

private theorem mul_inv (z : Plane) :
    ‖z‖ ^ 2 • inversion 0 1 z = z := by
  by_cases hz : z = 0
  · simp [hz]
  have h := norm_ne_zero_iff.mpr hz
  simp [inversion, smul_smul, h]

theorem variation_identity {x : Plane} (hx : x ≠ 0) (v : Plane) :
    ‖x‖ ^ 2 • fderiv ℝ (inversion 0 1) x v +
      (2 * ⟪x, v⟫) • inversion 0 1 x = v := by
  have hd := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.smul
    (hasFDerivAt_inversion (R := 1) hx).differentiableAt.hasFDerivAt
  have he : (fun y : Plane => ‖y‖ ^ 2) • inversion (0 : Plane) 1 = id :=
    funext mul_inv
  rw [he] at hd
  simpa [two_smul, two_mul] using DFunLike.congr_fun (hd.unique (hasFDerivAt_id _)) v

theorem inversion_remainder {x v : Plane} (hx : x ≠ 0) (hy : x + v ≠ 0) :
    ‖inversion 0 1 (x + v) - inversion 0 1 x - fderiv ℝ (inversion 0 1) x v‖ ≤
    3 * ‖v‖ ^ 2 / (‖x‖ ^ 2 * ‖x + v‖) := by
  have h₁ := mul_inv (x+v)
  rw [norm_add_sq_real] at h₁
  have h₂ := variation_identity hx v
  have he : ‖x‖ ^ 2 • (inversion 0 1 (x + v) - inversion 0 1 x -
      fderiv ℝ (inversion 0 1) x v) =
      (2 * ⟪x, v⟫) • (inversion 0 1 x - inversion 0 1 (x+v)) -
        ‖v‖ ^ 2 • inversion 0 1 (x+v) := by
    rw [smul_sub, smul_sub, mul_inv, eq_sub_of_add_eq h₂, ← sub_add,
      show ‖x‖^2 • inversion 0 1 (x+v) =
         (x+v) - (2 * ⟪x, v⟫ + ‖v‖ ^ 2) • inversion 0 1 (x+v) from by
        rw [add_assoc, add_smul] at h₁
        exact eq_sub_of_add_eq h₁]
    module
  have px := norm_pos_iff.mpr hx
  have py := norm_pos_iff.mpr hy
  rw [← mul_le_mul_iff_right₀ (sq_pos_of_pos px)]
  nth_rw 1 [← Real.norm_of_nonneg (sq_nonneg ‖x‖)]
  rw [← norm_smul, he]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, ← dist_eq_norm_sub, dist_inversion_inversion hx hy,
      dist_zero_right, dist_zero_right, dist_comm x (x+v), dist_self_add_left,
      ← dist_zero_right (inversion _ _ _), dist_inversion_center, dist_zero_right,
      Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  calc
    _ ≤ 2 * (‖x‖ * ‖v‖) * (1 ^ 2 / (‖x‖ * ‖x + v‖) * ‖v‖) +
        ‖v‖ ^ 2 * (1 ^ 2 / ‖x + v‖) := by gcongr; exact abs_real_inner_le_norm _ _
    _ = _ := by field_simp; ring

variable {R W L m : ℝ} {X V : Plane → Plane} {w : Plane → ℝ}

private theorem separation {a b : Plane} (hsmall : L ≤ m / 2)
    (hx : m * ‖a-b‖ ≤ ‖X a - X b‖) (hv : ‖V a - V b‖ ≤ L * ‖a-b‖) :
    m / 2 * ‖a-b‖ ≤ ‖(X+V) a - (X+V) b‖ := by
  rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm]
  have h := norm_sub_norm_le (X a - X b) (-(V a - V b))
  rw [norm_neg, sub_neg_eq_add] at h
  linarith only [h, hx, hv, mul_le_mul_of_nonneg_right hsmall (norm_nonneg (a-b))]

theorem weighted_remainder {a b : Plane} (hw : ‖w b‖ ≤ W) (hm : 0 < m)
    (hx : m * ‖a-b‖ ≤ ‖X a - X b‖) (hv : ‖V a - V b‖ ≤ L * ‖a-b‖)
    (hsmall : L ≤ m / 2) (hne : b ≠ a) :
    ‖logKernel w (X+V) a b - logKernel w X a b - logVariation w X V a b‖ ≤
      6 * W * L^2 / m^3 * envelope (a-b) := by
  have hd := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have hW := (norm_nonneg _).trans hw
  have hy := separation hsmall hx hv
  rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm] at hy
  simp only [logKernel, logVariation, Pi.add_apply, add_sub_add_comm, ← smul_sub, norm_smul]
  have h := inversion_remainder (norm_pos_iff.mp ((mul_pos hm hd).trans_le hx))
    (norm_pos_iff.mp ((mul_pos (half_pos hm) hd).trans_le hy))
  calc
    _ ≤ W * (3 * (L * ‖a-b‖) ^ 2 / ((m * ‖a-b‖) ^ 2 * (m / 2 * ‖a-b‖))) := by
      refine mul_le_mul hw (h.trans ?_) (norm_nonneg _) hW
      gcongr
    _ = 6 * W * L^2 / m^3 * ‖a-b‖⁻¹ := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)

/-- An estimate uniform in both the position of the test label and the
direction of perturbation. L is any Lipschitz bound on the displacement V.
This controls the Taylor remainder in supremum norm on the open disk. -/
theorem force_remainder (hw : Measurable w) (hW : 0 ≤ W)
    (hwb : ∀ b ∈ ball 0 R, ‖w b‖ ≤ W)
    (hx : Measurable X) (hv : Measurable V) (hm : 0 < m) (hL : 0 ≤ L)
    (hsmall : L ≤ m / 2)
    (hsep : ∀ a ∈ ball 0 R, ∀ b ∈ ball 0 R, m * ‖a-b‖ ≤ ‖X a - X b‖)
    (hvel : ∀ a ∈ ball 0 R, ∀ b ∈ ball 0 R, ‖V a - V b‖ ≤ L * ‖a-b‖)
    {a : Plane} (ha : a ∈ ball 0 R) :
    ‖(∫ b in ball 0 R, logKernel w (X+V) a b) - (∫ b in ball 0 R, logKernel w X a b) -
      (∫ b in ball 0 R, logVariation w X V a b)‖ ≤
      6 * W * L^2 / m^3 * budget R := by
  have hK := logKernel_measurable hw hx
  have hP := logKernel_measurable hw (hx.add hv)
  have hV := logVariation_measurable hw hx hv
  have iK := (dominated_force hK (C := W/m) (by positivity)
    (fun x h₁ y h₂ => log_bound (hwb y h₂) hm (hsep x h₁ y h₂)) ha).1
  have iP := (dominated_force hP (C := W/(m/2)) (by positivity)
    (fun x h₁ y h₂ => log_bound (hwb y h₂) (half_pos hm)
      (separation hsmall (hsep x h₁ y h₂) (hvel x h₁ y h₂))) ha).1
  have iV := (dominated_force hV (C := W * L / m^2) (by positivity)
    (fun x h₁ y h₂ => variation_bound (hwb y h₂) hm (hsep x h₁ y h₂) (hvel x h₁ y h₂) hL) ha).1
  rw [← integral_sub iP iK, ← integral_sub (f := fun b => logKernel w (X+V) a b -
     logKernel w X a b) (Integrable.sub iP iK) iV]
  exact (dominated_force (K := fun x y => logKernel w (X+V) x y - logKernel w X x y -
      logVariation w X V x y) ((hP.sub hK).sub hV) (C := 6 * W * L^2 / m^3)
    (by positivity) (fun x h₁ y h₂ => weighted_remainder (hwb y h₂) hm (hsep x h₁ y h₂)
      (hvel x h₁ y h₂) hsmall) ha).2

#print axioms Dust.Force.force_remainder

/-- Fréchet derivative at every label in any real normed parameter space whose
linear displacements have uniformly controlled Lipschitz constant. -/
theorem force_frechet {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (V : P →ₗ[ℝ] Plane → Plane)
    (hw : Measurable w) (hW : 0 ≤ W) (hwb : ∀ b ∈ ball 0 R, ‖w b‖ ≤ W)
    (hx : Measurable X) (hv : ∀ p, Measurable (V p)) (hm : 0 < m) (hL : 0 < L)
    (hsep : ∀ a ∈ ball 0 R, ∀ b ∈ ball 0 R, m * ‖a-b‖ ≤ ‖X a - X b‖)
    (hvel : ∀ p, ∀ a ∈ ball 0 R, ∀ b ∈ ball 0 R, ‖V p a - V p b‖ ≤ L * ‖p‖ * ‖a-b‖)
    {a : Plane} (ha : a ∈ ball 0 R) :
    ∃ D : P →L[ℝ] Plane, (∀ p, D p = ∫ b in ball 0 R, logVariation w X (V p) a b) ∧
      HasFDerivAt (fun p => ∫ b in ball 0 R, logKernel w (X+V p) a b) D 0 := by
  have bounds := fun p => dominated_force (logVariation_measurable hw hx (hv p))
    (C := W * (L * ‖p‖) / m^2) (by positivity)
    (fun x h₁ y h₂ => variation_bound (hwb y h₂) hm (hsep x h₁ y h₂)
      (hvel p x h₁ y h₂) (by positivity)) ha
  let A : P →ₗ[ℝ] Plane := {
    toFun := fun p => ∫ b in ball 0 R, logVariation w X (V p) a b
    map_add' := by
      intro p q
      rw [← integral_add (bounds p).1 (bounds q).1]
      simp only [logVariation, map_add, Pi.add_apply, add_sub_add_comm, smul_add]
    map_smul' := by
      intro c p
      simp only [RingHom.id_apply, logVariation, map_smul, Pi.smul_apply, ← smul_sub]
      simp_rw [smul_comm (w _) c, integral_smul]
    }
  have bound : ∀ p, ‖A p‖ ≤ (W * L / m^2 * budget R) * ‖p‖ := by
    intro p
    exact (bounds p).2.trans (le_of_eq (by ring))
  refine ⟨A.mkContinuous _ bound, fun _ => rfl, ?_⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  apply Asymptotics.IsBigO.trans_isLittleO _
    (Asymptotics.isLittleO_norm_pow_id (n := 2) (by decide))
  refine Asymptotics.isBigO_iff.mpr ⟨6 * W * L^2 / m^3 * budget R, ?_⟩
  filter_upwards [ball_mem_nhds (0 : P) (by positivity : 0 < m / 2 / L)] with p hp
  have hs : L * ‖p‖ ≤ m / 2 := by
    rw [mul_comm]
    exact ((lt_div_iff₀ hL).mp (mem_ball_zero_iff.mp hp)).le
  simp only [zero_add, map_zero, add_zero, Real.norm_of_nonneg (sq_nonneg _)]
  exact (force_remainder hw hW hwb hx (hv p) hm (by positivity) hs hsep
    (hvel p) ha).trans (le_of_eq (by ring))
end Dust.Force
#print axioms Dust.Force.force_frechet
open scoped ENNReal

namespace Dust.Force
variable {R W L m : ℝ} {X : Plane → Plane} {w : Plane → ℝ}

abbrev diskMeasure (R : ℝ) := volume.restrict (ball (0 : Plane) R)

private theorem finite_disk (R : ℝ) : IsFiniteMeasure (diskMeasure R) := by
  constructor
  rw [diskMeasure, Measure.restrict_apply_univ]
  exact measure_ball_lt_top

/-- All exponents from 1 through infinity. The function F agrees with the
integrated force on the entire Lipschitz ball of radius m/(2L). -/
theorem force_frechet_Lp (q : ℝ≥0∞) [Fact (1 ≤ q)]
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (V : P →ₗ[ℝ] Plane → Plane)
    (hw : Measurable w) (hW : 0 ≤ W) (hwb : ∀ b ∈ ball 0 R, ‖w b‖ ≤ W)
    (hx : Measurable X) (hv : ∀ p, Measurable (V p)) (hm : 0 < m) (hL : 0 < L)
    (hsep : ∀ a ∈ ball 0 R, ∀ b ∈ ball 0 R, m * ‖a-b‖ ≤ ‖X a - X b‖)
    (hvel : ∀ p, ∀ a ∈ ball 0 R, ∀ b ∈ ball 0 R, ‖V p a - V p b‖ ≤ L * ‖p‖ * ‖a-b‖) :
    ∃ (F : P → Lp Plane q (diskMeasure R)) (D : P →L[ℝ] Lp Plane q (diskMeasure R)),
      (∀ p, L * ‖p‖ ≤ m / 2 → ∀ᵐ a ∂diskMeasure R,
        F p a = ∫ b in ball 0 R, logKernel w (X+V p) a b) ∧
      (∀ p, ∀ᵐ a ∂diskMeasure R, D p a = ∫ b in ball 0 R, logVariation w X (V p) a b) ∧
      HasFDerivAt F D 0 := by
  classical
  let : IsFiniteMeasure (diskMeasure R) := finite_disk R
  have hb : 0 ≤ budget R := integral_nonneg (fun x => envelope_nonneg x)
  let C : ℝ := (measureUnivNNReal (diskMeasure R) : ℝ) ^ q.toReal⁻¹
  let f (p : P) (a : Plane) := ∫ b in ball 0 R, logKernel w (X+V p) a b
  let g (p : P) (a : Plane) := ∫ b in ball 0 R, logVariation w X (V p) a b
  have fmem (p : P) (hp : L * ‖p‖ ≤ m / 2) : MemLp (f p) q (diskMeasure R) := by
    have hK := logKernel_measurable hw (hx.add (hv p))
    apply MemLp.of_bound hK.integral_prod_right.aestronglyMeasurable (W/(m/2) * budget R)
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_ball (x := (0:Plane)) (ε := R))]
      with a ha
    exact (dominated_force hK (C := W/(m/2)) (by positivity)
      (fun x h₁ y h₂ => log_bound (hwb y h₂) (half_pos hm)
        (separation hp (hsep x h₁ y h₂) (hvel p x h₁ y h₂))) ha).2
  let F (p : P) : Lp Plane q (diskMeasure R) :=
    if h : L * ‖p‖ ≤ m / 2 then (fmem p h).toLp _ else 0
  have hf (p : P) (hp : L * ‖p‖ ≤ m / 2) : (F p : Plane → Plane) =ᵐ[diskMeasure R] f p := by
    simp only [F, dite_eq_left hp]
    exact (fmem p hp).coeFn_toLp
  have bound (p : P) (a : Plane) (ha : a ∈ ball 0 R) :
      ‖g p a‖ ≤ W * (L * ‖p‖) / m^2 * budget R :=
    (dominated_force (logVariation_measurable hw hx (hv p))
      (C := W * (L * ‖p‖) / m^2) (by positivity)
      (fun x h₁ y h₂ => variation_bound (hwb y h₂) hm (hsep x h₁ y h₂)
        (hvel p x h₁ y h₂) (by positivity)) ha).2
  have mem : ∀ᵐ a ∂diskMeasure R, a ∈ ball 0 R := ae_restrict_mem measurableSet_ball
  have gmem (p : P) : MemLp (g p) q (diskMeasure R) :=
    MemLp.of_bound (logVariation_measurable hw hx (hv p)).integral_prod_right.aestronglyMeasurable
      _ (mem.mono (bound p))
  let A : P →ₗ[ℝ] Lp Plane q (diskMeasure R) := {
    toFun := fun p => (gmem p).toLp _
    map_add' := by
      intro p r
      apply Lp.ext
      filter_upwards [mem, (gmem (p+r)).coeFn_toLp, Lp.coeFn_add ((gmem p).toLp _) ((gmem r).toLp _),
        (gmem p).coeFn_toLp, (gmem r).coeFn_toLp] with a ha h₁ h₂ h₃ h₄
      obtain ⟨D, e, _⟩ := force_frechet V hw hW hwb hx hv hm hL hsep hvel ha
      rw [h₁, h₂, Pi.add_apply, h₃, h₄]
      simp only [g, ← e, map_add]
    map_smul' := by
      intro c p
      apply Lp.ext
      filter_upwards [mem, (gmem (c • p)).coeFn_toLp, Lp.coeFn_smul c ((gmem p).toLp _),
        (gmem p).coeFn_toLp] with a ha h₁ h₂ h₃
      obtain ⟨D, e, _⟩ := force_frechet V hw hW hwb hx hv hm hL hsep hvel ha
      rw [h₁, RingHom.id_apply, h₂, Pi.smul_apply, h₃]
      simp only [g, ← e, map_smul]
    }
  have hA (p : P) : ‖A p‖ ≤ C * (W * L / m^2 * budget R) * ‖p‖ := by
    have h : ∀ᵐ a ∂diskMeasure R, ‖A p a‖ ≤ W * (L * ‖p‖) / m^2 * budget R := by
      filter_upwards [mem, (gmem p).coeFn_toLp] with a ha e
      exact e.symm ▸ bound p a ha
    exact (Lp.norm_le_of_ae_bound (by positivity) h).trans (le_of_eq (by unfold C; ring))
  let D := A.mkContinuous _ hA
  refine ⟨F, D, hf, fun p => (gmem p).coeFn_toLp, ?_⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  apply Asymptotics.IsBigO.trans_isLittleO _
    (Asymptotics.isLittleO_norm_pow_id (n := 2) (by decide))
  refine Asymptotics.isBigO_iff.mpr ⟨C * (6 * W * L^2 / m^3 * budget R), ?_⟩
  filter_upwards [ball_mem_nhds (0 : P) (by positivity : 0 < m / 2 / L)] with p hp
  have hs : L * ‖p‖ ≤ m / 2 := by
    rw [mul_comm]
    exact ((lt_div_iff₀ hL).mp (mem_ball_zero_iff.mp hp)).le
  have he : ∀ᵐ a ∂diskMeasure R, ‖(F p - F 0 - D p) a‖ ≤
      6 * W * (L * ‖p‖)^2 / m^3 * budget R := by
    filter_upwards [mem, Lp.coeFn_sub (F p - F 0) (D p), Lp.coeFn_sub (F p) (F 0),
      hf p hs, hf 0 (by simp; positivity), (gmem p).coeFn_toLp] with a ha e₁ e₂ e₃ e₄ e₅
    rw [e₁, Pi.sub_apply, e₂, Pi.sub_apply, e₃, e₄, show D p a = g p a from e₅]
    simp only [f, map_zero, add_zero]
    exact force_remainder hw hW hwb hx (hv p) hm (by positivity) hs hsep (hvel p) ha
  rw [zero_add, Real.norm_of_nonneg (sq_nonneg _)]
  exact (Lp.norm_le_of_ae_bound (by positivity) he).trans (le_of_eq (by unfold C; ring))
end Dust.Force
#print axioms Dust.Force.force_frechet_Lp
