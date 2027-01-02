import Ring.FiniteTaylor
import Ring.Normalize
import Ring.LpBridge

noncomputable section
open MeasureTheory Real Set Metric Filter Topology
namespace Dust.Finite
open Dust.Force

/-- The parameter may vary both the positions and the weights. Only unit-ball
bounds on the labels that are actually integrated are needed. -/
structure Family (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] (R H W : ℝ) where
  V : P →ₗ[ℝ] (Plane → Plane)
  g : P →ₗ[ℝ] (Plane → ℝ)
  hv : ∀ y, Measurable (V y)
  hg : ∀ y, Measurable (g y)
  vb : ∀ y, ‖y‖ ≤ 1 → ∀ q ∈ ball 0 R, |V y q 0| ≤ H
  lip : ∀ y, ‖y‖ ≤ 1 → ∀ p ∈ ball 0 R, ∀ q ∈ ball 0 R, ‖V y p-V y q‖ ≤ H*‖p-q‖
  gb : ∀ y, ‖y‖ ≤ 1 → ∀ q ∈ ball 0 R, ‖g y q‖ ≤ W

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {ε R m W H a b : ℝ} (x : Base ε R m W) (f : Family P R H W)

def Family.step (v : P) (h : ‖v‖ ≤ 1) : Step R H W :=
  ⟨f.V v, f.g v, f.hv v, f.hg v, f.vb v h, f.lip v h, f.gb v h⟩

def perturbed (a b : ℝ) (y : P) : DiskKernel :=
  kernel ε a b (x.X + f.V y) (x.w + f.g y)

def differential (a b : ℝ) (y : P) : DiskKernel :=
  linearResponse ε a b x.X x.w (f.V y) (f.g y)

lemma nearby_integrable (he : 0 < ε) (he' : ε ≤ 1)
    (hab : a^2+b^2 ≤ 1) (hm : 0 < m) (hH : 0 < H) (hW : 0 ≤ W) :
    ∀ᶠ y in 𝓝 (0:P), (∀ p ∈ ball 0 R, Integrable (perturbed x f a b y p) (diskMeasure R)) ∧
      MemLp (fun p => ∫ q in ball 0 R, perturbed x f a b y p q) 2 (diskMeasure R) := by
  have near : ∀ᶠ y in 𝓝 (0:P), Chart ε R m (x.X + f.V y) ∧
      ∀ q ∈ ball 0 R, ‖(x.w + f.g y) q‖ ≤ W+W := by
    apply normalized_eventually
    · simp only [map_zero, add_zero]
      exact ⟨x.chart hm, fun q hq => (x.wb q hq).trans (le_add_of_nonneg_right hW)⟩
    filter_upwards [small_steps hm hH] with t ht
    intro v hv
    rw [map_smul, map_smul]
    refine ⟨(chart_shift he he' hm hH x.radii x.stretch (f.vb v hv) (f.lip v hv)
      (t := t) ⟨ht.1.le, ht.2.2⟩).1, ?_⟩
    intro q hq
    rw [Pi.add_apply, Pi.smul_apply]
    apply (norm_add_le _ _).trans
    refine add_le_add (x.wb q hq) ?_
    rw [norm_smul, Real.norm_of_nonneg ht.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2.1).trans (f.gb v hv q hq)
  filter_upwards [near] with y hy
  have meas : StronglyMeasurable (Function.uncurry (perturbed x f a b y)) :=
    measurable_kernel (x.hx.add (f.hv y)) (x.hw.add (f.hg y))
  have bd : BoundedDisk R ((W+W)*(2*π)/m) (perturbed x f a b y) :=
    fun p hp q hq hn => kernel_bound he hab hm (by positivity) hn (hy.2 q hq)
      (hy.1.radii p hp).1 (hy.1.radii q hq).1 (hy.1.stretch p hp q hq)
  exact ⟨fun _ hp => (dominated_force meas (by positivity) bd hp).1,
    dominated_force_L2 meas (by positivity) bd⟩

theorem finite_frechet (he : 0 < ε) (he' : ε ≤ 1)
    (hab : a^2+b^2 ≤ 1) (hm : 0 < m) (hH : 0 < H) (hW : 0 ≤ W) :
    ∃ (F : P → Lp ℝ 2 (diskMeasure R)) (A : P →L[ℝ] Lp ℝ 2 (diskMeasure R)),
      (∀ᶠ y in 𝓝 (0:P), ∀ᵐ p ∂diskMeasure R, F y p = ∫ q in ball 0 R, perturbed x f a b y p q) ∧
      (∀ y, ∀ᵐ p ∂diskMeasure R, A y p = ∫ q in ball 0 R, differential x f a b y p q) ∧
      HasFDerivAt F A 0 := by
  have hs : ∀ (c : ℝ) h, differential x f a b (c • h) =
      fun p q => c * differential x f a b h p q := by
    intro c h
    funext p q
    simp only [differential, map_smul, linearResponse_smul]
  refine disk_frechet (K := perturbed x f a b) (D := differential x f a b)
    (C := W*(92*π*(H+H/m))/m + W*(2*π)/m) (by positivity)
    (nearby_integrable x f he he' hab hm hH hW)
    (fun h => linearResponse_meas x.hx x.hw (f.hv h) (f.hg h))
    (scale_bound hs (fun v hv => linearResponse_bound he he' hab hm hH hW (x.chart hm)
      x.wb (f.vb v hv) (f.lip v hv) (f.gb v hv))) ?_ ?_ (normalized_limit hs ?_)
  · intro p _ q _ _ u v
    simp only [differential, map_add, linearResponse_add]
  · intro p _ q _ _ c h
    rw [hs]
  intro η hη
  filter_upwards [finite_taylor x he he' hab hm hH hW hη] with t ht
  intro v hv
  simp only [perturbed, map_smul, map_zero, add_zero]
  exact ht (f.step v hv)
end Dust.Finite
#print axioms Dust.Finite.finite_frechet
