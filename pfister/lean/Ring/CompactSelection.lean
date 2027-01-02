import Ring.UniformVariation
noncomputable section
open MeasureTheory Real Metric Set Filter Topology
namespace Dust.Finite
open Dust.Force

theorem selected_compact {α : Type*} [TopologicalSpace α] [FirstCountableTopology α]
    {K : Set α} (hc : IsCompact K) (f : ℝ → α) (hf : ∀ ε, f ε ∈ K)
    {F : ℝ → α → ℝ}
    (lim : ∀ y ∈ K, ∀ e : ℕ → ℝ, Tendsto e atTop (𝓝[>] 0) →
      Tendsto (f ∘ e) atTop (𝓝 y) → Tendsto (fun n => F (e n) (f (e n))) atTop (𝓝 0)) :
    Tendsto (fun ε => F ε (f ε)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  by_contra! bad
  obtain ⟨e,he,hbad⟩ := exists_seq_forall_of_frequently bad
  obtain ⟨y,hy,φ,hφ,hs⟩ := hc.tendsto_subseq (fun n => hf (e n))
  have t := lim y hy (e ∘ φ) (he.comp hφ.tendsto_atTop) hs
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp t δ hδ).exists
  exact (not_lt_of_ge (hbad (φ n))) hn

lemma selection_mul {f g : ℝ → ℝ} {B : ℝ} (hg : ∀ ε, ‖g ε‖ ≤ B)
    (hf : Tendsto f (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε => g ε * f ε) (𝓝[>] 0) (𝓝 0) := by
  have ht := hf.norm.const_mul B
  rw [norm_zero, mul_zero] at ht
  apply squeeze_zero_norm _ ht
  intro ε
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hg ε) (norm_nonneg _)

structure Perturbation (R B m W L : ℝ) where
  X : Plane → Plane
  hx : Measurable X
  bound : ∀ p ∈ ball 0 R, ‖X p‖ ≤ B
  stretch : ∀ p ∈ ball 0 R, ∀ q ∈ ball 0 R, m*‖p-q‖ ≤ ‖X p-X q‖
  d : Directions X R W L

end Dust.Finite
