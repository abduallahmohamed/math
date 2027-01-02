import Ring.ShellTransfer
noncomputable section
open MeasureTheory FourierTransform TemperedDistribution
open scoped BoundedContinuousFunction ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 900000
variable {s : ℝ}

abbrev Neighbors := Coeff × Coeff × Coeff

theorem overlap_exists (hs : 3/2 < s) (q : ℕ) :
    ∃ T : Neighbors →L[ℝ] Coeff, ∀ R f x y z,
      OnRing hs q (R/2) f x → OnRing hs q R f y → OnRing hs q (2*R) f z →
      ∀ p : Domain, p.ofLp ∈ band →
        sobolevEmbed hs (T (x,y,z)) p = (rescale q R f p.ofLp : ℂ) := by
  obtain ⟨L,hL⟩ := ring_transfer hs q 2 (by norm_num)
  obtain ⟨H,hH⟩ := ring_transfer hs q (1/2) (by norm_num)
  obtain ⟨A,hA⟩ := join_exists hs 1 2 (by norm_num) (by norm_num)
  obtain ⟨B,hB⟩ := join_exists hs 2 4 (by norm_num) (by norm_num)
  let left : Neighbors →L[ℝ] Coeff := L.comp (.fst ℝ _ _)
  let mid : Neighbors →L[ℝ] Coeff := (ContinuousLinearMap.fst ℝ _ _).comp (.snd ℝ _ _)
  let right : Neighbors →L[ℝ] Coeff := H.comp ((ContinuousLinearMap.snd ℝ _ _).comp (.snd ℝ _ _))
  refine ⟨B.comp ((A.comp (left.prod mid)).prod right),?_⟩
  intro R f x y z hx hy hz p hp
  obtain ⟨hl,hr⟩ := hp
  apply hB (A (L x,y)) (H z)
  · intro hu
    apply hA
    · intro ht
      have he := hL _ _ _ hx p (by linarith) (by linarith)
      rwa [div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at he
    · intro ht
      exact hy p ht hu
  · intro ht
    have he := hH _ _ _ hz p (by linarith) (by linarith)
    rwa [show 2*R*(1/2) = R by ring] at he

end Dust.Spectral.Spatial
