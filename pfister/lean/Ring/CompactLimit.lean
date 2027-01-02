import Ring.BandLift

noncomputable section
open Filter Topology
open scoped SchwartzMap ContDiff
namespace Dust.Spectral

theorem compact_limit {ι : Type*} {l : Filter ι} (f : ι → 𝓢(Plane,ℂ))
    (hs : ∀ᶠ i in l, ∀ p : Plane, 3 < ‖p‖ → f i p = 0)
    (hd : ∀ n : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ i in l,
      ∀ p : Plane, ‖iteratedFDeriv ℝ n (f i) p‖ ≤ δ) :
    Tendsto f l (𝓝 0) := by
  apply ((schwartz_withSeminorms ℝ Plane ℂ).tendsto_nhds _ _).mpr
  rintro ⟨k,n⟩ ε he
  filter_upwards [hs,hd n (ε/2 / 3^k) (by positivity)] with i hi hi'
  rw [sub_zero]
  apply lt_of_le_of_lt _ (half_lt_self he)
  apply SchwartzMap.seminorm_le_bound ℝ k n (f i) (half_pos he).le
  intro x
  by_cases h : ‖x‖ ≤ 3
  · apply (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h k) (hi' x)
      (norm_nonneg _) (by positivity)).trans
    rw [mul_div_cancel₀ _ (by positivity : (3:ℝ)^k ≠ 0)]
  · have hz : (f i : Plane → ℂ) =ᶠ[𝓝 x] (0 : Plane → ℂ) :=
      (continuous_norm.continuousAt.eventually (lt_mem_nhds (lt_of_not_ge h))).mono hi
    rw [(hz.iteratedFDeriv ℝ n).eq_of_nhds]
    simp [show 0 ≤ ε / 2 by positivity]

end Dust.Spectral
