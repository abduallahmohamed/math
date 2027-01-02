import Ring.DiskVariation

noncomputable section
open Set Metric
namespace Dust.Finite
open Dust.Force

/-- Uniform bounds for radii and the separation of two labels in a chart. -/
structure Chart (ε R m : ℝ) (X : Plane → Plane) : Prop where
  radii : ∀ p ∈ ball 0 R, 1/2 ≤ 1+ε*X p 0 ∧ 1+ε*X p 0 ≤ 2
  stretch : ∀ p ∈ ball 0 R, ∀ q ∈ ball 0 R, m*‖p-q‖ ≤ ‖X p-X q‖

/-- A common time interval for all directions with a given Lipschitz bound. -/
theorem chart_shift {ε R m H t : ℝ} {X V : Plane → Plane}
    (he : 0 < ε) (he' : ε ≤ 1) (hm : 0 < m) (hH : 0 < H)
    (hr : ∀ p ∈ ball 0 R, 3/4 ≤ 1+ε*X p 0 ∧ 1+ε*X p 0 ≤ 3/2)
    (hs : ∀ p ∈ ball 0 R, ∀ q ∈ ball 0 R, 2*m*‖p-q‖ ≤ ‖X p-X q‖)
    (hv : ∀ p ∈ ball 0 R, |V p 0| ≤ H)
    (hl : ∀ p ∈ ball 0 R, ∀ q ∈ ball 0 R, ‖V p-V q‖ ≤ H*‖p-q‖)
    (ht : t ∈ Icc 0 (min (1/(4*H)) (m/H))) :
    Chart ε R m (fun p => X p + t • V p) ∧
    ∀ p ∈ ball 0 R, ∀ q ∈ ball 0 R,
      ‖V p-V q‖ ≤ (H+H/m)*‖(X p+t • V p)-(X q+t • V q)‖ := by
  obtain ⟨ht0, ht'⟩ := ht
  obtain ⟨hr', hs'⟩ := le_min_iff.mp ht'
  have hsmall : t * H ≤ m := (le_div_iff₀ hH).mp hs'
  have sep (p : Plane) (hp : p ∈ ball 0 R) (q : Plane) (hq : q ∈ ball 0 R) :
      m*‖p-q‖ ≤ ‖(X p+t • V p)-(X q+t • V q)‖ := by
    rw [add_sub_add_comm, ← smul_sub]
    have h := norm_sub_norm_le (X p-X q) (-(t • (V p-V q)))
    rw [norm_neg, sub_neg_eq_add, norm_smul, Real.norm_of_nonneg ht0] at h
    linarith only [h, hs p hp q hq, mul_le_mul_of_nonneg_left (hl p hp q hq) ht0,
      mul_le_mul_of_nonneg_right hsmall (norm_nonneg (p-q))]
  refine ⟨⟨?_, sep⟩, ?_⟩
  · intro p hp
    have h : |ε * (t * V p 0)| ≤ 1/4 := by
      rw [abs_mul, abs_mul, abs_of_pos he, abs_of_nonneg ht0]
      calc
        _ ≤ 1 * (t * H) := by gcongr; exact hv p hp
        _ ≤ 1/4 := by linarith only [(le_div_iff₀ (by positivity : 0 < 4*H)).mp hr']
    rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    obtain ⟨h1, h2⟩ := abs_le.mp h
    constructor <;> linarith [hr p hp]
  · intro p hp q hq
    apply (hl p hp q hq).trans
    calc
      _ = H/m * (m*‖p-q‖) := by field_simp
      _ ≤ _ := mul_le_mul (le_add_of_nonneg_left hH.le) (sep p hp q hq)
        (by positivity) (by positivity)

end Dust.Finite
#print axioms Dust.Finite.chart_shift
