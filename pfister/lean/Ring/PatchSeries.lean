import Ring.PatchCut
import Ring.StretchBound
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 280000

open Filter Topology
variable {s : ℝ}

variable {r : ℝ}

theorem dyad_grows (hr : 1 ≤ r) : Tendsto (dyad r) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).atTop_mul_const (by linarith : 0 < r)

theorem dyad_summable (r : ℝ) : Summable (fun j => (dyad r j)⁻¹ ^ 2) := by
  have h := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ (2⁻¹ : ℝ)^2)
    (by norm_num)).mul_right (r⁻¹ ^ 2)
  apply h.congr
  intro j
  simp only [dyad,mul_inv,mul_pow,inv_pow,← pow_mul,Nat.mul_comm 2 j]

theorem annular_series (hs : 3/2 < s) (hr : 1 ≤ r) {χ : FullCut} (hχ : UnitCut χ) :
    ∃ L : ℕ → Shells →L[ℝ] Coeff, Summable L ∧ ∀ (a : Shells) (f : Space → ℝ),
      (∀ j, OnRing hs 4 (dyad r j) f (a j)) →
      ∀ j (p : Domain), sobolevEmbed hs (L j a) p =
        ((ballPart χ (dyad r (j+1)) p.ofLp - ballPart χ (dyad r j) p.ofLp : ℝ) : ℂ) *
          (f p.ofLp : ℂ) := by
  obtain ⟨M,hM⟩ := annular_operator hs χ
  choose A ha he using fun j => stretch_bound hs (hr.trans (dyad_bound hr j))
  let L := fun j => ((dyad r j)⁻¹ ^ 4) •
    ((A j).comp (M.comp (BoundedContinuousFunction.evalCLM ℝ j : Shells →L[ℝ] Coeff)))
  refine ⟨L,?_,?_⟩
  · apply Summable.of_norm_bounded ((dyad_summable r).mul_right ‖M‖)
    intro j
    have hj : 0 < dyad r j := lt_of_lt_of_le (by linarith) (dyad_bound hr j)
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro a
    change ‖(dyad r j)⁻¹ ^ 4 • A j (M (a j))‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (dyad r j)⁻¹ ^ 4)]
    calc
      _ ≤ (dyad r j)⁻¹ ^ 4 * ((dyad r j)^2 * (‖M‖ * ‖a‖)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply ((A j).le_of_opNorm_le (ha j) _).trans
        exact mul_le_mul_of_nonneg_left ((M.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (a.norm_coe_le_norm j) (norm_nonneg _))) (sq_nonneg _)
      _ = _ := by field_simp
  · intro a f h j p
    have hj : 0 < dyad r j := lt_of_lt_of_le (by linarith) (dyad_bound hr j)
    change sobolevEmbed hs ((dyad r j)⁻¹ ^ 4 • A j (M (a j))) p = _
    rw [map_smul,smul_apply,he,hM,show dyad r (j+1) = 2*dyad r j by
      unfold dyad; rw [pow_succ]; ring]
    exact annular_eval hχ hs hj (h j) p

end Dust.Spectral.Spatial
