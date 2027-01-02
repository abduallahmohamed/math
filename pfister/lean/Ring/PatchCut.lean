import Ring.FieldPatch
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 280000

open Filter Topology
variable {s : ℝ}

def ballPart (χ : FullCut) (R : ℝ) (x : Space) := χ.val (R⁻¹ • x)

theorem ball_operator (hs : 3/2 < s) (χ : FullCut) {R : ℝ} (hR : 0 < R) :
    ∃ A : ScalarOp, ∀ x (p : Domain), sobolevEmbed hs (A x) p =
      (ballPart χ R p.ofLp : ℂ) * sobolevEmbed hs x p := by
  have hd : ContDiff ℝ ∞ (ballPart χ R) := χ.smooth.comp
    (show ContDiff ℝ ∞ (fun x : Space => R⁻¹ • x) by fun_prop)
  have hc : HasCompactSupport (ballPart χ R) :=
    χ.compact.comp_homeomorph (Homeomorph.smulOfNeZero R⁻¹ (inv_ne_zero hR.ne'))
  exact cut_mul_exists hs hd hc

structure UnitCut (χ : FullCut) : Prop where
  inside : ∀ x, radial x ≤ 1 → χ.val x = 1
  outside : ∀ x, 2 ≤ radial x → χ.val x = 0

theorem ball_inside {χ : FullCut} (h : UnitCut χ) {R : ℝ} (hr : 0 < R) (x : Space)
    (hx : radial x ≤ R) : ballPart χ R x = 1 := by
  apply h.inside
  rw [radial_scale,abs_of_pos (inv_pos.mpr hr),inv_mul_le_iff₀ hr,mul_one]
  exact hx

theorem ball_outside {χ : FullCut} (h : UnitCut χ) {R : ℝ} (hr : 0 < R) (x : Space)
    (hx : 2*R ≤ radial x) : ballPart χ R x = 0 := by
  apply h.outside
  rw [radial_scale,abs_of_pos (inv_pos.mpr hr),le_inv_mul_iff₀ hr,mul_comm]
  exact hx

theorem annular_operator (hs : 3/2 < s) (χ : FullCut) :
    ∃ M : ScalarOp, ∀ x (p : Domain), sobolevEmbed hs (M x) p =
      ((ballPart χ 2 p.ofLp - χ.val p.ofLp : ℝ) : ℂ) * sobolevEmbed hs x p := by
  obtain ⟨A,hA⟩ := ball_operator hs χ (by norm_num : (0:ℝ) < 2)
  obtain ⟨B,hB⟩ := cut_mul_exists hs χ.smooth χ.compact
  refine ⟨A-B,fun x p => ?_⟩
  change sobolevEmbed hs (A x - B x) p = _
  rw [map_sub,sub_apply,hA,hB,Complex.ofReal_sub,sub_mul]

theorem annular_eval {χ : FullCut} (h : UnitCut χ) (hs : 3/2 < s)
    {R : ℝ} (hr : 0 < R) {f : Space → ℝ} {a : Coeff} (ha : OnRing hs 4 R f a)
    (p : Domain) :
    R⁻¹ ^ 4 • (((ballPart χ 2 (R⁻¹ • p).ofLp - χ.val (R⁻¹ • p).ofLp : ℝ) : ℂ) *
      sobolevEmbed hs a (R⁻¹ • p)) =
      ((ballPart χ (2*R) p.ofLp - ballPart χ R p.ofLp : ℝ) : ℂ) * (f p.ofLp : ℂ) := by
  have he : ballPart χ (2*R) p.ofLp = ballPart χ 2 (R⁻¹ • p).ofLp := by
    rw [WithLp.ofLp_smul,ballPart,ballPart,smul_smul,mul_inv]
  rw [he,show ballPart χ R p.ofLp = χ.val (R⁻¹ • p).ofLp by rw [WithLp.ofLp_smul]; rfl]
  by_cases hl : 1 ≤ radial (R⁻¹ • p).ofLp
  · by_cases hu : radial (R⁻¹ • p).ofLp ≤ 4
    · rw [ha _ hl hu,rescale,WithLp.ofLp_smul,smul_inv_smul₀ hr.ne',Complex.real_smul]
      push_cast
      field_simp
    · rw [ball_outside h (by norm_num) _ (by linarith),h.outside _ (by linarith)]
      simp
  · rw [ball_inside h (by norm_num) _ (by linarith),h.inside _ (by linarith)]
    simp

end Dust.Spectral.Spatial
