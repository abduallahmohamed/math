import Ring.FiniteFrechet

noncomputable section
open MeasureTheory Real Set Metric Filter Topology
namespace Dust.Finite
open Dust.Force

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {ε R m W H : ℝ} (x : Base ε R m W) (f : Family P R H W)

/-- Translations of the parameter at which the force can be differentiated
by recentering the base and allowing the larger weight bound. -/
def admissible : Set P :=
  {y | ∃ d : ℝ, 0 < d ∧ ∃ z : Base ε R d (W+W),
    z.X = x.X + f.V y ∧ z.w = x.w + f.g y}

theorem admissible_nhds (he : 0 < ε) (he' : ε ≤ 1)
    (hm : 0 < m) (hH : 0 < H) (hW : 0 ≤ W)
    (hr : ∀ p ∈ ball 0 R, 7/8 ≤ 1+ε*x.X p 0 ∧ 1+ε*x.X p 0 ≤ 5/4) :
    admissible x f ∈ 𝓝 (0:P) := by
  change ∀ᶠ y in 𝓝 (0:P), y ∈ admissible x f
  apply normalized_eventually
  · refine ⟨m, hm, ⟨x.X, x.w, x.hx, x.hw,
      fun q hq => (x.wb q hq).trans (le_add_of_nonneg_right hW), x.radii, x.stretch⟩,
      ?_, ?_⟩ <;> simp
  have hi : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hsmall : 0 < 1/(8*H) := by positivity
  filter_upwards [small_steps hm hH, hi.eventually (ge_mem_nhds hsmall)] with t ht ht'
  intro v hv
  have hs := (chart_shift he he' hm hH x.radii x.stretch (f.vb v hv) (f.lip v hv)
    (t := t) ⟨ht.1.le, ht.2.2⟩).1.stretch
  refine ⟨m/2, half_pos hm, ⟨x.X + f.V (t • v), x.w + f.g (t • v),
    x.hx.add (f.hv _), x.hw.add (f.hg _), ?_, ?_, ?_⟩, rfl, rfl⟩
  · intro q hq
    rw [map_smul, Pi.add_apply, Pi.smul_apply]
    apply (norm_add_le _ _).trans
    refine add_le_add (x.wb q hq) ?_
    rw [norm_smul, Real.norm_of_nonneg ht.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2.1).trans (f.gb v hv q hq)
  · intro p hp
    have h : |ε * (t * f.V v p 0)| ≤ 1/8 := by
      rw [abs_mul, abs_mul, abs_of_pos he, abs_of_pos ht.1]
      calc
        _ ≤ 1 * (t * H) := by
          have ht0 := ht.1.le
          gcongr
          exact f.vb v hv p hp
        _ ≤ 1/8 := by linarith only [(le_div_iff₀ (by positivity : 0 < 8*H)).mp ht']
    rw [map_smul, Pi.add_apply, Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    obtain ⟨h1, h2⟩ := abs_le.mp h
    constructor <;> linarith [hr p hp]
  · rw [map_smul, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact hs
end Dust.Finite
#print axioms Dust.Finite.admissible_nhds
