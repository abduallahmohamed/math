import Ring.Force
import Mathlib.MeasureTheory.Function.L2Space

/-! A domination criterion in the disk. The index can be selected
independently at every thickness. No measurability of that selection is
required, since integration is only over source and target labels. -/
noncomputable section
open Set Metric MeasureTheory Filter Topology
namespace Dust.Force

abbrev DiskKernel := Plane → Plane → ℝ

def fieldError (R : ℝ) (K J : DiskKernel) (p : Plane) : ℝ :=
  (∫ q in ball (0:Plane) R, K p q) - ∫ q in ball (0:Plane) R, J p q

def squaredError (R : ℝ) (K J : DiskKernel) :=
  ∫ p in ball (0:Plane) R, ‖fieldError R K J p‖^2

variable {R C : ℝ}
def BoundedDisk (R C : ℝ) (K : DiskKernel) : Prop :=
  ∀ p ∈ ball 0 R, ∀ q ∈ ball 0 R, q ≠ p → ‖K p q‖ ≤ C * envelope (p-q)

theorem fieldError_integrable {K J : DiskKernel} (hc : 0 ≤ C)
    (hk : StronglyMeasurable (Function.uncurry K)) (hj : StronglyMeasurable (Function.uncurry J))
    (bk : BoundedDisk R C K) (bj : BoundedDisk R C J) :
    IntegrableOn (fun p => ‖fieldError R K J p‖^2) (ball 0 R) := by
  exact ((dominated_force_L2 hk hc bk).sub (dominated_force_L2 hj hc bj)).norm.integrable_sq

theorem selected_limit {K J : ℝ → DiskKernel} (hc : 0 ≤ C)
    (hk : ∀ ε, StronglyMeasurable (Function.uncurry (K ε)))
    (hj : ∀ ε, StronglyMeasurable (Function.uncurry (J ε)))
    (bk : ∀ᶠ ε in 𝓝[>] (0:ℝ), BoundedDisk R C (K ε))
    (bj : ∀ ε, BoundedDisk R C (J ε))
    (lim : ∀ p ∈ ball 0 R, ∀ q ∈ ball 0 R, q ≠ p →
      Tendsto (fun ε => K ε p q - J ε p q) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    Tendsto (fun ε => squaredError R (K ε) (J ε)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have pt (p : Plane) (hp : p ∈ ball 0 R) :
      Tendsto (fun ε => fieldError R (K ε) (J ε) p) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hi := (show Integrable _ _ from (translated_envelope hp).1).const_mul (C+C)
    have h := tendsto_integral_filter_of_dominated_convergence
      (F := fun ε q => K ε p q - J ε p q) (f := fun _ => (0:ℝ))
      (l := 𝓝[>] (0:ℝ)) _ (by
        apply Eventually.of_forall
        intro ε
        exact (((hk ε).sub (hj ε)).comp_measurable
          (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
      (by
        filter_upwards [bk] with ε he
        filter_upwards [ae_restrict_mem measurableSet_ball, Measure.ae_ne _ p] with q hq hn
        rw [add_mul]
        exact (norm_sub_le _ _).trans (add_le_add (he p hp q hq hn) (bj ε p hp q hq hn)))
      hi (by
        filter_upwards [ae_restrict_mem measurableSet_ball, Measure.ae_ne _ p] with q hq hn
        exact lim p hp q hq hn)
    rw [integral_zero] at h
    apply h.congr'
    filter_upwards [bk] with ε he
    exact integral_sub (dominated_force (hk ε) hc he hp).1 (dominated_force (hj ε) hc (bj ε) hp).1
  have hi : IntegrableOn (fun _ : Plane => (C*budget R + C*budget R)^2) (ball 0 R) :=
    integrableOn_const measure_ball_lt_top.ne
  unfold squaredError
  have zero : (0:ℝ) = ∫ _ in ball (0:Plane) R, (0:ℝ) := by simp
  conv_rhs => rw [zero]
  apply tendsto_integral_filter_of_dominated_convergence _ _ _ hi
  · filter_upwards [ae_restrict_mem measurableSet_ball] with p hp
    simpa using (pt p hp).norm.pow 2
  · filter_upwards [bk] with ε he
    exact (fieldError_integrable hc (hk ε) (hj ε) he (bj ε)).aestronglyMeasurable
  · filter_upwards [bk] with ε he
    filter_upwards [ae_restrict_mem measurableSet_ball] with p hp
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add
      (dominated_force (hk ε) hc he hp).2 (dominated_force (hj ε) hc (bj ε) hp).2)) 2

theorem uniform_integral {ι : Type*} {K : ℝ → ι → DiskKernel} {J : ι → DiskKernel}
    (hc : 0 ≤ C) (hk : ∀ ε i, StronglyMeasurable (Function.uncurry (K ε i)))
    (hj : ∀ i, StronglyMeasurable (Function.uncurry (J i)))
    (bk : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i, BoundedDisk R C (K ε i))
    (lim : ∀ f : ℝ → ι, ∀ p ∈ ball 0 R, ∀ q ∈ ball 0 R, q ≠ p →
      Tendsto (fun ε => K ε (f ε) p q - J (f ε) p q) (𝓝[>] (0:ℝ)) (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i, IntegrableOn
      (fun p => ‖fieldError R (K ε i) (J i) p‖^2) (ball 0 R) ∧
      squaredError R (K ε i) (J i) < η := by
  classical
  have bj (i : ι) : BoundedDisk R C (J i) := by
    intro p hp q hq hn
    have h : Tendsto (fun ε => K ε i p q) (𝓝[>] (0:ℝ)) (𝓝 (J i p q)) := by
      simpa using (lim (fun _ => i) p hp q hq hn).add_const (J i p q)
    exact le_of_tendsto h.norm (bk.mono fun _ he => he i p hp q hq hn)
  cases isEmpty_or_nonempty ι with
  | inl e => exact Eventually.of_forall fun _ i => isEmptyElim i
  | inr e =>
    let bad (ε : ℝ) (i : ι) := ¬ squaredError R (K ε i) (J i) < η
    have pick : ∀ ε, ∃ i, (∃ j, bad ε j) → bad ε i := by
      intro ε
      by_cases h : ∃ j, bad ε j
      · exact ⟨h.choose, fun _ => h.choose_spec⟩
      · exact ⟨e.some, fun hh => False.elim (h hh)⟩
    choose f hf using pick
    have h := selected_limit (K := fun ε => K ε (f ε)) (J := fun ε => J (f ε))
      hc (fun ε => hk ε (f ε)) (fun ε => hj (f ε))
      (bk.mono fun ε he => he (f ε)) (fun ε => bj (f ε)) (lim f)
    filter_upwards [bk, h.eventually (gt_mem_nhds hη)] with ε he ho
    intro i
    refine ⟨fieldError_integrable hc (hk ε i) (hj i) (he i) (bj i), ?_⟩
    exact Classical.byContradiction fun hbad => hf ε ⟨i,hbad⟩ ho
end Dust.Force
#print axioms Dust.Force.uniform_integral
