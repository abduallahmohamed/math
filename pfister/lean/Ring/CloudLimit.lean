import Ring.LabelLimit
noncomputable section
open Set Dust.Finite Filter Topology MeasureTheory
open scoped ContDiff
namespace Dust.Spectral
theorem weighted_bound {E W V Z : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (B : W →L[ℝ] V →L[ℝ] V) (I : V →L[ℝ] Z)
    {F G : E → V} {p : E × W} (hf : DifferentiableAt ℝ F p.1)
    (hg : DifferentiableAt ℝ G p.1) {A δ : ℝ} (hw : ‖p.2‖ ≤ A)
    (he : ‖F p.1 - G p.1‖ ≤ δ) (hd : ‖fderiv ℝ F p.1 - fderiv ℝ G p.1‖ ≤ δ) :
    let J := fun (H : E → V) (q : E × W) => I (B q.2 (H q.1))
    let C := ‖I‖ * ‖B‖ * (A+1) * δ
    ‖J F p - J G p‖ ≤ C ∧ ‖fderiv ℝ (J F) p - fderiv ℝ (J G) p‖ ≤ C := by
  have hδ := (norm_nonneg _).trans he
  have hA := (norm_nonneg _).trans hw
  dsimp only
  constructor
  · rw [← map_sub, ← map_sub]
    refine (I.le_opNorm _).trans ?_
    have h := B.le_opNorm₂ p.2 (F p.1 - G p.1)
    calc
      _ ≤ ‖I‖ * (‖B‖ * A * δ) := by gcongr; exact h.trans (by gcongr)
      _ ≤ _ := by nlinarith [show 0 ≤ ‖I‖ * ‖B‖ * δ by positivity]
  have d (H : E → V) (h : DifferentiableAt ℝ H p.1) :=
    I.hasFDerivAt.comp p ((B.hasFDerivAt.comp p hasFDerivAt_snd).clm_apply
      (h.hasFDerivAt.comp p hasFDerivAt_fst))
  simp only [Function.comp_def] at d
  rw [(d F hf).fderiv,(d G hg).fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro q
  change ‖I (B p.2 (fderiv ℝ F p.1 q.1) + B q.2 (F p.1)) -
    I (B p.2 (fderiv ℝ G p.1 q.1) + B q.2 (G p.1))‖ ≤ _
  rw [← map_sub,add_sub_add_comm,← map_sub,← map_sub,← sub_apply]
  refine (I.le_opNorm _).trans ?_
  have hq := (fderiv ℝ F p.1 - fderiv ℝ G p.1).le_opNorm q.1
  calc
    _ ≤ ‖I‖ * (‖B‖ * A * (δ * ‖q‖) + ‖B‖ * ‖q‖ * δ) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply (norm_add_le _ _).trans
      apply add_le_add
      · apply (B.le_opNorm₂ _ _).trans
        have h1 := norm_fst_le q
        have h2 : ‖(fderiv ℝ F p.1 - fderiv ℝ G p.1) q.1‖ ≤ δ * ‖q‖ := hq.trans (by gcongr)
        gcongr
      · apply (B.le_opNorm₂ _ _).trans
        have h2 := norm_snd_le q
        gcongr
    _ = _ := by ring

variable {K : Type} [TopologicalSpace K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsFiniteMeasure μ]

theorem cloud_uniform {a b t A : ℝ} {n : ℕ} (hu : a^2+b^2 ≤ 1) (hA : 0 ≤ A)
    (ht : 1 < t) (hn : t ≤ 2*n) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ hr : e ∈ Ioc (0:ℝ) (1/24),
      ∀ p : C(K,XY) × C(K,ℝ), p.1 ∈ positions K → ‖p.2‖ ≤ A →
      let F := cloud μ ((regular_profile (radialGood a b hr)).lift_cont hn)
      let G := cloud μ ((regular_profile (flatGood a b)).lift_cont hn)
      ‖F p - G p‖ < δ ∧ ‖fderiv ℝ F p - fderiv ℝ G p‖ < δ := by
  let C := ‖labelIntegral μ‖ * ‖labelWeight (K := K)‖ * (A+1)
  have hC : 0 ≤ C := by unfold C; positivity
  have hε : 0 < δ / (C+1) := by positivity
  have hs : C * (δ / (C+1)) < δ := by
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    nlinarith
  filter_upwards [along_uniform (K := K) hu ht hn hε] with e he
  intro hr p hp hw
  obtain ⟨hf,hg⟩ := he hr p.1 hp
  have d {g : XY × XY → ℝ} (h : SliceRegular g) :=
    (along_deriv (h.lift_smooth ht hn) hp).differentiableAt
  have H := weighted_bound labelWeight (labelIntegral μ) (p := p)
    (d (regular_profile (radialGood a b hr))) (d (regular_profile (flatGood a b))) hw hf hg
  exact ⟨H.1.trans_lt hs,H.2.trans_lt hs⟩
end Dust.Spectral
