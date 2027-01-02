import Ring.ShellGraph

noncomputable section
namespace Dust.Spectral.Spatial
variable {s : ℝ}

theorem shell_mul_exists (hs : 3/2 < s) :
    ∃ T : Shells →L[ℝ] Shells →L[ℝ] Shells,
      ∀ a b j, T a b j = strongMul hs (a j) (b j) := by
  have hb (a b : Shells) (j : ℕ) :
      ‖strongMul hs (a j) (b j)‖ ≤ ‖strongMul hs‖ * ‖a‖ * ‖b‖ := by
    refine ((strongMul hs (a j)).le_opNorm (b j)).trans ?_
    exact mul_le_mul ((strongMul_bound hs _).trans
      (mul_le_mul_of_nonneg_left (a.norm_coe_le_norm j) (norm_nonneg (strongMul hs))))
      (b.norm_coe_le_norm j) (norm_nonneg _) (by positivity)
  choose M hM using fun a : Shells => bounded_rows
    (fun j => (strongMul hs (a j)).comp (BoundedContinuousFunction.evalCLM ℝ j))
    (‖strongMul hs‖ * ‖a‖) (by positivity) (hb a)
  have he (a b : Shells) (j : ℕ) : M a b j = strongMul hs (a j) (b j) := hM a b j
  let L : Shells →ₗ[ℝ] Shells →L[ℝ] Shells :=
    { toFun := M
      map_add' := by
        intro a b
        apply ContinuousLinearMap.ext
        intro d
        ext j : 1
        simp [he]
      map_smul' := by
        intro c a
        apply ContinuousLinearMap.ext
        intro d
        ext j : 1
        simp [he] }
  have hl (a : Shells) : ‖L a‖ ≤ ‖strongMul hs‖ * ‖a‖ := by
    apply (M a).opNorm_le_bound (by positivity)
    intro b
    apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
    intro j
    rw [he]
    exact hb a b j
  exact ⟨L.mkContinuous _ hl,he⟩

theorem shell_mul_graph (hs : 3/2 < s) (q k : ℕ) (r : ℝ)
    (T : Shells →L[ℝ] Shells →L[ℝ] Shells)
    (ht : ∀ a b j, T a b j = strongMul hs (a j) (b j))
    (x y : Coeff × Shells) (hx : x ∈ shellSpace hs q r) (hy : y ∈ shellSpace hs k r) :
    (strongMul hs x.1 y.1,T x.2 y.2) ∈ shellSpace hs (q+k) r := by
  intro j p hl hr
  simp only [ht, strongMul_apply, hx j p hl hr, hy j p hl hr, pow_add,
    Complex.real_smul, Complex.ofReal_mul]
  ring

end Dust.Spectral.Spatial
