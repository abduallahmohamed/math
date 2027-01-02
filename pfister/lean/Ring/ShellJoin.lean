import Ring.SpatialCutMul
import Ring.SphereThree
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
noncomputable section
open MeasureTheory FourierTransform TemperedDistribution
open scoped BoundedContinuousFunction ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 900000
variable {s : ℝ}

theorem join_exists (hs : 3/2 < s) (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    ∃ T : Coeff × Coeff →L[ℝ] Coeff, ∀ x y (p : Domain) (v : ℂ),
      (radial p.ofLp ≤ b → sobolevEmbed hs x p = v) →
      (a ≤ radial p.ofLp → sobolevEmbed hs y p = v) →
      sobolevEmbed hs (T (x,y)) p = v := by
  let A : ContDiffBump (0 : Domain) := ⟨a,b,ha,hab⟩
  have hd : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ (A : Domain → ℝ)) :=
    Complex.ofRealCLM.contDiff.comp A.contDiff
  obtain ⟨z,hz⟩ := smooth_coord hs hd (A.hasCompactSupport.comp_left rfl)
  let L := strongMul hs z
  refine ⟨L.comp (.fst ℝ _ _) + .snd ℝ _ _ - L.comp (.snd ℝ _ _),?_⟩
  intro x y p v hx hy
  change sobolevEmbed hs (strongMul hs z x + y - strongMul hs z y) p = v
  rw [map_sub,map_add,sub_apply,add_apply,strongMul_apply,strongMul_apply,hz]
  change (A p : ℂ) * sobolevEmbed hs x p + sobolevEmbed hs y p -
    (A p : ℂ) * sobolevEmbed hs y p = v
  have he : dist p 0 = radial p.ofLp := by rw [dist_zero_right,radial_euclidean]
  by_cases hl : radial p.ofLp ≤ a
  · rw [A.one_of_mem_closedBall (Metric.mem_closedBall.mpr (he.trans_le hl)),hx (hl.trans hab.le)]
    simp
  rw [hy (le_of_not_ge hl)]
  by_cases hr : radial p.ofLp ≤ b
  · rw [hx hr]; ring
  rw [A.zero_of_le_dist ((le_of_not_ge hr).trans_eq he.symm)]
  simp

end Dust.Spectral.Spatial
