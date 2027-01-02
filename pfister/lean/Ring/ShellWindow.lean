import Ring.ShellOverlap
noncomputable section
open MeasureTheory FourierTransform TemperedDistribution
open scoped BoundedContinuousFunction ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 900000
variable {s : ℝ}

theorem bounded_rows {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : ℕ → E →L[ℝ] F) (C : ℝ) (hc : 0 ≤ C)
    (hu : ∀ z j, ‖L j z‖ ≤ C * ‖z‖) :
    ∃ T : E →L[ℝ] (ℕ →ᵇ F), ∀ z j, T z j = L j z := by
  have hd (z : E) : Continuous (fun j => L j z) := continuous_of_discreteTopology
  let A : E →ₗ[ℝ] (ℕ →ᵇ F) :=
    { toFun := fun z => BoundedContinuousFunction.ofNormedAddCommGroup _ (hd z) _ (hu z)
      map_add' := by
        intro z w
        ext j : 1
        exact map_add (L j) z w
      map_smul' := by
        intro a z
        ext j : 1
        exact map_smul (L j) a z }
  have ha (z) : ‖A z‖ ≤ C * ‖z‖ :=
    BoundedContinuousFunction.norm_ofNormedAddCommGroup_le (hd z) (by positivity) (hu z)
  exact ⟨A.mkContinuous C ha,fun _ _ => rfl⟩

def slot : ℕ → (Coeff × Shells) →L[ℝ] Coeff
  | 0 => .fst ℝ _ _
  | j+1 => (BoundedContinuousFunction.evalCLM ℝ j).comp (.snd ℝ _ _)

theorem slot_bound (j : ℕ) (z : Coeff × Shells) : ‖slot j z‖ ≤ ‖z‖ := by
  cases j with
  | zero => exact norm_fst_le z
  | succ j => exact (z.2.norm_coe_le_norm j).trans (norm_snd_le z)

def window (j : ℕ) := (slot j).prod ((slot (j+1)).prod (slot (j+2)))

theorem window_bound (j : ℕ) (z : Coeff × Shells) : ‖window j z‖ ≤ ‖z‖ := by
  change ‖(slot j z,slot (j+1) z,slot (j+2) z)‖ ≤ _
  rw [Prod.norm_def,Prod.norm_def,max_le_iff,max_le_iff]
  exact ⟨slot_bound _ _,slot_bound _ _,slot_bound _ _⟩

def dyad (r : ℝ) (j : ℕ) := 2^j * r

theorem widen_exists (hs : 3/2 < s) (q : ℕ) :
    ∃ T : (Coeff × Shells) →L[ℝ] Shells, ∀ r f x (a : Shells),
      OnRing hs q (r/2) f x → (∀ j, OnRing hs q (dyad r j) f (a j)) →
      ∀ j (p : Domain), p.ofLp ∈ band →
        sobolevEmbed hs (T (x,a) j) p = (rescale q (dyad r j) f p.ofLp : ℂ) := by
  obtain ⟨A,hA⟩ := overlap_exists hs q
  obtain ⟨T,hT⟩ := bounded_rows (fun j => A.comp (window j)) ‖A‖ (norm_nonneg _)
    (fun z j => (A.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (window_bound j z) (norm_nonneg _)))
  refine ⟨T,?_⟩
  intro r f x a hx ha j p hp
  have hl : OnRing hs q (dyad r j/2) f (slot j (x,a)) := by
    cases j with
    | zero => simp only [dyad,pow_zero,one_mul]; exact hx
    | succ k =>
      rw [show dyad r (k+1)/2 = dyad r k by unfold dyad; rw [pow_succ]; ring]
      exact ha k
  have hr := ha (j+1)
  rw [show dyad r (j+1) = 2*dyad r j by unfold dyad; rw [pow_succ]; ring] at hr
  rw [hT]
  exact hA _ _ _ _ _ hl (ha j) hr p hp

end Dust.Spectral.Spatial
