import Ring.ShellInput
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 1400000

open Filter Topology
variable {U : Set Space} {s r : ℝ} {hs : 3/2 < s}

structure ShellData (hs : 3/2 < s) (R : ℝ) (z : Interior) (f : Space → ℝ) : Prop where
  smooth : ContDiff ℝ 2 f
  value : ∀ x ∈ band, z.1 (R • x) = (1+radial (R • x)) * f (R • x)
  grad : ∀ i : Fin 3, ∀ x ∈ band, z.2.1 i (R • x) =
    (1+radial (R • x))^2 * partialD i.succ f (R • x)
  src : ∀ p : Domain, p.ofLp ∈ band →
    sobolevEmbed hs z.2.2 p = (rescale 4 R (spaceLap f) p.ofLp : ℂ)

theorem shell_data (hs : 3/2 < s) (R : ℝ) (hR : 1 ≤ R) :
    ∃ T : Interior →L[ℝ] Interior, ‖T‖ ≤ 4 ∧ ∀ z f, ShellData hs R z f →
      InteriorData band hs (T z) (rescale 1 R f) := by
  obtain ⟨T,hn,ht⟩ := shell_input R hR
  refine ⟨T,hn,fun z f h => ⟨rescale_c2 _ _ h.smooth,?_,?_,?_⟩⟩
  · intro x hx
    rw [(ht z).1 x hx,h.value x hx,rescale]
    have hp : 0 < 1+radial (R • x) := by unfold radial; positivity
    field_simp
  · intro i x hx
    rw [(ht z).2.1 i x hx,h.grad i x hx,
      rescale_partial _ _ (h.smooth.differentiable (by norm_num)),rescale]
    have hp : 0 < 1+radial (R • x) := by unfold radial; positivity
    norm_num
    field_simp
  · intro p hp
    rw [(ht z).2.2,map_smul,smul_apply,h.src p hp,
      rescale_lap _ _ h.smooth]
    have hr : R ≠ 0 := by linarith
    simp only [Complex.real_smul,rescale,← Complex.ofReal_mul]
    congr 1
    norm_num
    field_simp

theorem shell_gain (hs : 3/2 < s) :
    ∃ (χ : Cut band) (C : ℝ), (∀ x, 3/4 ≤ radial x → radial x ≤ 5 → χ.val x = 1) ∧
      ∀ R : ℝ, 1 ≤ R → ∃ T : Interior →L[ℝ] Coeff, ‖T‖ ≤ C ∧
        ∀ z f, ShellData hs R z f → LocalRep (s+2) (T z) (χ.val * rescale 1 R f) := by
  obtain ⟨χ,hχ⟩ := shell_cut
  obtain ⟨A,ha⟩ := interior_gain band hs χ
  refine ⟨χ,‖A‖*4,hχ,fun R hR => ?_⟩
  obtain ⟨T,hn,ht⟩ := shell_data hs R hR
  exact ⟨A.comp T,(A.opNorm_comp_le T).trans (mul_le_mul_of_nonneg_left hn (norm_nonneg _)),
    fun z f h => ha _ _ (ht z f h)⟩

end Dust.Spectral.Spatial
