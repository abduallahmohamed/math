import Ring.MovingKernel

open Filter Topology Set
namespace Dust.Spectral

private theorem axis_error {f : Space → ℝ} {g : Fin 3 → Space → ℝ}
    (hc : ∀ i, Continuous (g i))
    (hd : ∀ x i, HasLineDerivAt ℝ f (g i x) x (axisStep i))
    (x : Space) {c : ℝ} (hpos : 0 < c) (i : Fin 3) (a : Space → Space)
    (ha : Continuous a) (ha0 : a 0 = x) :
    ∀ᶠ h in 𝓝 (0 : Space),
      ‖f (a h + h i • axisStep i) - f (a h) - g i x * h i‖ ≤ c / 3 * ‖h‖ := by
  obtain ⟨δ,hδ,hball⟩ := Metric.continuousAt_iff.mp ((hc i).continuousAt (x := x))
    (c / 3) (by positivity)
  have h₁ : Tendsto a (𝓝 0) (𝓝 x) := ha0 ▸ ha.tendsto 0
  have h₂ : Tendsto (fun h : Space => h i • axisStep i) (𝓝 0) (𝓝 0) := by
    have ht : Continuous (fun h : Space => h i • axisStep i) := by fun_prop
    simpa using ht.tendsto 0
  filter_upwards [Metric.tendsto_nhds.mp h₁ (δ/2) (half_pos hδ),
    Metric.tendsto_nhds.mp h₂ (δ/2) (half_pos hδ)] with h hh hk
  let u := h i • axisStep i
  let γ := fun t : ℝ => a h + t • u
  have der (t : ℝ) : HasDerivAt (fun s => f (γ s)) (h i * g i (γ t)) t := by
    have ht := (hd (γ t) i).smul (h i)
    unfold HasLineDerivAt at ht
    rw [hasDerivAt_iff_isLittleO_nhds_zero] at ht ⊢
    simpa only [γ, u, add_smul, ← add_assoc, zero_add, zero_smul, add_zero, smul_eq_mul] using ht
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one
    (fun t _ => (der t).continuousAt.continuousWithinAt) (fun t _ => der t)
  have hdist : dist (γ t) x < δ := by
    refine (dist_triangle _ (a h) _).trans_lt ?_
    rw [show γ t = a h + t • u from rfl, dist_eq_norm, add_sub_cancel_left,
      norm_smul,Real.norm_of_nonneg ht.1.le]
    rw [dist_zero_right] at hk
    exact (add_lt_add ((mul_le_of_le_one_left (norm_nonneg _) ht.2.le).trans_lt hk) hh).trans_eq
      (add_halves δ)
  have hb := hball hdist
  rw [dist_eq_norm] at hb
  change h i * g i (γ t) = (f (a h + (1:ℝ) • u) - f (a h + (0:ℝ) • u)) / (1 - 0) at he
  rw [one_smul,zero_smul,add_zero,sub_zero,div_one] at he
  change ‖f (a h + u) - f (a h) - g i x * h i‖ ≤ _
  rw [← he,mul_comm (h i), ← sub_mul,norm_mul]
  exact mul_le_mul hb.le (norm_le_pi_norm h i) (norm_nonneg _) (by positivity)

/-- Continuous derivatives along the coordinate axes give a full derivative by
telescoping the three coordinate increments. -/
theorem axis_differentiable {f : Space → ℝ} {g : Fin 3 → Space → ℝ}
    (hc : ∀ i, Continuous (g i))
    (hd : ∀ x i, HasLineDerivAt ℝ f (g i x) x (axisStep i)) :
    Differentiable ℝ f := by
  intro x
  let D : Space →L[ℝ] ℝ := ∑ i : Fin 3, g i x • ContinuousLinearMap.proj i
  suffices HasFDerivAt f D x from this.differentiableAt
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hpos
  let a := fun h : Space => x + h 0 • axisStep 0
  let b := fun h : Space => a h + h 1 • axisStep 1
  filter_upwards [axis_error hc hd x hpos 0 (fun _ => x) continuous_const rfl,
    axis_error hc hd x hpos 1 a (by unfold a; fun_prop) (by simp [a]),
    axis_error hc hd x hpos 2 b (by unfold b a; fun_prop) (by simp [b,a])] with h h₀ h₁ h₂
  have he : b h + h 2 • axisStep 2 = x + h := by
    ext i
    fin_cases i <;> simp [b,a,axisStep,spacePart,basis]
  rw [he] at h₂
  have hs := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h₀ h₁)) h₂)
  convert hs using 1
  · congr 1
    simp only [D,Fin.sum_univ_three,add_apply,smul_apply,
      ContinuousLinearMap.proj_apply,smul_eq_mul,b,a]
    ring
  · ring

end Dust.Spectral
