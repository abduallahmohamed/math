import Ring.LogMeasure

noncomputable section
open MeasureTheory Real Set Metric Filter Topology
namespace Dust.Finite

variable {R ε : ℝ} {f : ℝ × ℝ → ℝ}
  {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
  {Y : α → ℝ × ℝ}

lemma test_bound (hR : 0 < R) (hf : ContDiff ℝ 1 f)
    (hz : ∀ p, R^2 ≤ p.1^2+p.2^2 → f p = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ p, ‖fderiv ℝ f p (1,0)‖ ≤ M) ∧
      (∀ p, ‖fderiv ℝ f p (0,1)‖ ≤ M) := by
  have dc (v : ℝ × ℝ) : Continuous (fun p => fderiv ℝ f p v) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : ℝ × ℝ) R).exists_bound_of_continuousOn
    ((dc (1,0)).prodMk (dc (0,1))).continuousOn
  have h (p : ℝ × ℝ) : ‖fderiv ℝ f p (1,0)‖ ≤ max 0 M ∧ ‖fderiv ℝ f p (0,1)‖ ≤ max 0 M := by
    by_cases hp : p.1^2+p.2^2 ≤ R^2
    · have mem : p ∈ closedBall (0:ℝ × ℝ) R := by
        rw [mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs]
        constructor <;> nlinarith [sq_abs p.1,sq_abs p.2,sq_nonneg p.1,sq_nonneg p.2]
      have b := (hM p mem).trans (le_max_right 0 M)
      rwa [Prod.norm_def,max_le_iff] at b
    have c : Continuous (fun p : ℝ × ℝ => p.1^2+p.2^2) := by fun_prop
    have ht : f =ᶠ[𝓝 p] (fun _ => (0:ℝ)) :=
      (c.continuousAt.eventually (lt_mem_nhds (lt_of_not_ge hp))).mono fun q hq => hz q hq.le
    simp [ht.fderiv_eq (𝕜 := ℝ)]
  exact ⟨_,le_max_left _ _,fun p => (h p).1,fun p => (h p).2⟩

/-- A fixed physical test disk and finite positive source measure.
No derivative bounds on the probe are needed as extra hypotheses. -/
theorem local_poisson (hR : 0 < R) (he : 0 < ε) (hε : ε*R ≤ 1/6)
    (hy : Measurable Y) (hb : ∀ i, (Y i).1^2+(Y i).2^2 ≤ R^2)
    (hf : ContDiff ℝ 1 f) (hz : ∀ p, R^2 ≤ p.1^2+p.2^2 → f p = 0) :
    (∫ p, ∫ i, testPair (weightX ε (srcRadius ε Y i)) (weightZ ε (srcRadius ε Y i))
      (Y i) f p ∂μ) = -(2*π*∫ i, f (Y i) ∂μ) ∧
    (∫ p, ∫ i, testPair (force ε (srcRadius ε Y i) 0 1)
      (fun x z => -force ε (srcRadius ε Y i) 1 0 x z) (Y i) f p ∂μ) = 0 ∧
    (∫ p, ∫ i, testPair flatX flatZ (Y i) f p ∂μ) = -(2*π*∫ i, f (Y i) ∂μ) ∧
    (∫ p, ∫ i, testPair flatZ (fun x z => -flatX x z) (Y i) f p ∂μ) = 0 := by
  obtain ⟨M,hm,hu,hv⟩ := test_bound hR hf hz
  have hs (i : α) : |ε*(Y i).1| ≤ 1/6 := by
    rw [abs_mul,abs_of_pos he]
    apply le_trans _ hε
    exact mul_le_mul_of_nonneg_left (by nlinarith [hb i,sq_abs (Y i).1,sq_nonneg (Y i).2]) he.le
  have hr (i : α) (x z : ℝ) (h : (x,z) ∈ puncture (2*R)) :
      1/2 ≤ srcRadius ε Y i+ε*x ∧ srcRadius ε Y i+ε*x ≤ 2 := by
    have hd : x^2+z^2 ≤ (2*R)^2 := h.2
    have hx : |x| ≤ 2*R := by nlinarith [sq_abs x,sq_nonneg z]
    have ht := mul_le_mul_of_nonneg_left hx he.le
    rw [← abs_of_pos he, ← abs_mul, abs_of_pos he] at ht
    unfold srcRadius
    constructor <;> linarith [(abs_le.mp ht).1,(abs_le.mp ht).2,(abs_le.mp (hs i)).1,
      (abs_le.mp (hs i)).2]
  have h0 (i : α) : 1/2 ≤ srcRadius ε Y i := by
    unfold srcRadius
    linarith [(abs_le.mp (hs i)).1]
  have ht (i : α) (p : ℝ × ℝ) (h : (2*R)^2 ≤ (p.1-(Y i).1)^2 + (p.2-(Y i).2)^2) :
      f p = 0 := hz p (by nlinarith [hb i,sq_nonneg (p.1+(Y i).1),sq_nonneg (p.2+(Y i).2)])
  have hl : 0 < 2*R := by positivity
  have hp := disk_poisson (μ := μ) hl he hm hy h0 hr hf hu hv ht
  exact ⟨hp.1,hp.2,disk_log hl hm hy hf hu hv ht⟩
end Dust.Finite
#print axioms Dust.Finite.local_poisson
