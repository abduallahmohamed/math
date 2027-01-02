import Ring.LinearResponse
import Ring.QuotientBound
import Ring.LocalGeometry

noncomputable section
open Real Metric
namespace Dust.Finite
open Dust.Force

variable {ε a b R m H W : ℝ} {X V : Plane → Plane} {w g : Plane → ℝ}

theorem linearResponse_bound (he : 0<ε) (he' : ε≤1) (hab : a^2+b^2≤1)
    (hm : 0<m) (hH : 0<H) (hW : 0≤W)
    (hc : Chart ε R m X) (hw : ∀ q ∈ ball 0 R, ‖w q‖ ≤ W)
    (hv : ∀ q ∈ ball 0 R, |V q 0| ≤ H)
    (hl : ∀ p ∈ ball 0 R, ∀ q ∈ ball 0 R, ‖V p-V q‖ ≤ H*‖p-q‖)
    (hg : ∀ q ∈ ball 0 R, ‖g q‖ ≤ W) :
    BoundedDisk R (W*(92*π*(H+H/m))/m + W*(2*π)/m) (linearResponse ε a b X w V g) := by
  intro p hp q hq hn
  have hs := hc.stretch p hp q hq
  have hd := (mul_pos hm (norm_pos_iff.mpr (sub_ne_zero.mpr hn.symm))).trans_le hs
  have h1 := hc.radii p hp
  have h2 := hc.radii q hq
  have hb : |V q 0| ≤ H+H/m := (hv q hq).trans (le_add_of_nonneg_right (by positivity))
  have hv' : ‖V p-V q‖ ≤ (H+H/m)*‖X p-X q‖ := by
    apply (hl p hp q hq).trans
    calc
      _ = H/m * (m*‖p-q‖) := by field_simp
      _ ≤ _ := mul_le_mul (le_add_of_nonneg_left hH.le) hs (by positivity) (by positivity)
  rw [linearResponse_eq he (lt_of_lt_of_le (by norm_num) h2.1)
    (lt_of_lt_of_le (by norm_num) h1.1) hd, add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    (dkernel_bound he he' hab hm (by positivity) hW hn (hw q hq) h1 h2 hs hb hv')
    (kernel_bound he hab hm hW hn (hg q hq) h1.1 h2.1 hs))

theorem scale_bound {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {D : P → DiskKernel} {C : ℝ} (hs : ∀ (c:ℝ) h, D (c • h) = fun p q => c * D h p q)
    (hb : ∀ h, ‖h‖ ≤ 1 → BoundedDisk R C (D h)) (h : P) :
    BoundedDisk R (C*‖h‖) (D h) := by
  intro p hp q hq hn
  let v := ‖h‖⁻¹ • h
  have hv : ‖v‖ ≤ 1 := by
    by_cases hh : h = 0
    · simp [v, hh]
    · simp [v, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hh)]
  have eh : ‖h‖ • v = h := by
    by_cases hh : h = 0
    · simp [hh]
    · exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hh) h
  have eq : D h = fun p q => ‖h‖ * D v p q := by
    simpa only [eh] using hs ‖h‖ v
  rw [eq, norm_mul, Real.norm_of_nonneg (norm_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (hb v hv p hp q hq hn) (norm_nonneg h)).trans_eq ?_
  ring

end Dust.Finite
#print axioms Dust.Finite.linearResponse_bound
#print axioms Dust.Finite.scale_bound
