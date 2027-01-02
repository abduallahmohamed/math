import Ring.PatchSeries
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 280000

open Filter Topology
variable {s : ℝ}

variable {r : ℝ}

theorem patch_assemble (hs : 3/2 < s) (hr : 1 ≤ r) :
    ∃ A : Pieces →L[ℝ] Coeff, ∀ z f, Patch hs 4 r z f →
      ∀ p : Domain, sobolevEmbed hs (A z) p = (f p.ofLp : ℂ) := by
  obtain ⟨χ,h₁,h₂⟩ := ball_cut (by norm_num : (0:ℝ) < 1)
  have hχ : UnitCut χ := ⟨h₁,by simpa using h₂⟩
  obtain ⟨L,hl,he⟩ := annular_series hs hr hχ
  have hp : 0 < r := by linarith
  obtain ⟨B,hB⟩ := ball_operator hs χ hp
  let T := ∑' j, L j
  refine ⟨B.comp (.fst ℝ _ _) + T.comp (.snd ℝ _ _),?_⟩
  intro z f hz p
  let v := fun j => (ballPart χ (dyad r j) p.ofLp : ℂ) * (f p.ofLp : ℂ)
  have hi : sobolevEmbed hs (B z.1) p = v 0 := by
    rw [hB]
    simp only [v,dyad,pow_zero,one_mul]
    by_cases h : radial p.ofLp ≤ 2*r
    · rw [hz.1 p h]
    · rw [ball_outside hχ hp _ (le_of_not_ge h)]
      simp
  let E := ((BoundedContinuousFunction.evalCLM ℝ p).comp (sobolevEmbed hs)).comp
    (ContinuousLinearMap.apply ℝ Coeff z.2)
  have ht : HasSum (fun j => sobolevEmbed hs (L j z.2) p) (sobolevEmbed hs (T z.2) p) :=
    hl.hasSum.map E E.continuous
  have hlim := ht.tendsto_sum_nat
  have hs' : sobolevEmbed hs (T z.2) p = (f p.ofLp : ℂ) - v 0 := by
    apply tendsto_nhds_unique hlim
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [(dyad_grows hr).eventually (eventually_ge_atTop (radial p.ofLp))] with n hn
    have hterm (j : ℕ) : sobolevEmbed hs (L j z.2) p = v (j+1) - v j := by
      rw [he z.2 f hz.2]
      simp only [v,Complex.ofReal_sub,sub_mul]
    simp_rw [hterm]
    rw [Finset.sum_range_sub]
    have hn' := ball_inside hχ (hp.trans_le (dyad_bound hr n)) p.ofLp hn
    simp [v,hn']
  change sobolevEmbed hs (B z.1 + T z.2) p = _
  rw [map_add,add_apply,hi,hs',add_sub_cancel]

end Dust.Spectral.Spatial
