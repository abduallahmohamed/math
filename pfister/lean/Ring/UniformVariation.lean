import Ring.PairUniform
import Ring.UniformIntegral

noncomputable section
open MeasureTheory Set Real Metric Filter Topology EuclideanGeometry
namespace Dust.Finite
open Dust.Force

structure Directions (X : Plane → Plane) (R W L : ℝ) where
  V : Plane → Plane
  w : Plane → ℝ
  hv : Measurable V
  hw : Measurable w
  wb : ∀ q ∈ ball 0 R, ‖w q‖ ≤ W
  vb : ∀ q ∈ ball 0 R, |V q 0| ≤ L
  vel : ∀ p ∈ ball 0 R, ∀ q ∈ ball 0 R, ‖V p-V q‖ ≤ L*‖X p-X q‖

variable {X : Plane → Plane} {a b R W L m : ℝ}

theorem uniform_variation (hx : Measurable X) (hu : a^2+b^2 ≤ 1)
    (hm : 0 < m) (hW : 0 ≤ W) (hl : 0 < L)
    (hr : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ p ∈ ball 0 R, 1/2 ≤ 1 + ε * X p 0 ∧ 1 + ε * X p 0 ≤ 2)
    (hs : ∀ p ∈ ball 0 R, ∀ q ∈ ball 0 R, m * ‖p-q‖ ≤ ‖X p - X q‖)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i : Directions X R W L,
      let K := dkernel ε a b X i.V i.w
      let J := fun p q => project a b (logVariation i.w X i.V p q)
      IntegrableOn (fun p => ‖fieldError R K J p‖^2) (ball 0 R) ∧ squaredError R K J < η := by
  refine uniform_integral (K := fun ε (i : Directions X R W L) => dkernel ε a b X i.V i.w)
    (J := fun i p q => project a b (logVariation i.w X i.V p q))
    (C := W*(92*π*L)/m) (by positivity) (fun _ i => dmeas hx i.hv i.hw)
    (fun i => (project a b).continuous.comp_stronglyMeasurable
      (logVariation_measurable i.hw hx i.hv)) ?_ ?_ hη
  · have hi : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hi.eventually (ge_mem_nhds zero_lt_one), hr] with ε he he' h
    exact fun i p hp q hq hne => dkernel_bound he he' hu hm hl hW hne (i.wb q hq) (h p hp)
      (h q hq) (hs p hp q hq) (i.vb q hq) (i.vel p hp q hq)
  intro f p hp q hq hn
  have hd := (mul_pos hm (norm_pos_iff.mpr (sub_ne_zero.mpr hn.symm))).trans_le (hs p hp q hq)
  let B := max L (L*‖X p-X q‖)
  have h (j : Fin 2) (ε : ℝ) : |((f ε).V p-(f ε).V q) j| ≤ B := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ j).trans (((f ε).vel p hp q hq).trans (le_max_right ..))
  have ht := pair_uniform (s := X q 0) (x := (X p-X q) 0) (z := (X p-X q) 1)
    (v := fun ε => (f ε).V q 0) (L := B) hu ((coords _) ▸ sq_pos_of_pos hd)
    (fun ε => ((f ε).vb q hq).trans (le_max_left ..)) (h 0) (h 1)
  have ht' := ht.norm.const_mul W
  rw [norm_zero, mul_zero] at ht'
  apply squeeze_zero_norm _ ht'
  intro ε
  rw [project_diff a b X _ _ p q (norm_pos_iff.mp hd), dkernel, ← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_right ((f ε).wb q hq) (norm_nonneg _)
end Dust.Finite
#print axioms Dust.Finite.uniform_variation
