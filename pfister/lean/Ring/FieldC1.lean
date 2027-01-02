import Ring.Canonical
import Ring.OpenChart
import Ring.UniformResponse
import Ring.OpNorm

noncomputable section
open MeasureTheory Real Set Metric Filter Topology
namespace Dust.Finite
open Dust.Force

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {ε R m W H a b : ℝ} (x : Base ε R m W) (f : Family P R H W)

theorem local_error (he : 0 < ε) (he' : ε ≤ 1)
    (hab : a^2+b^2 ≤ 1) (hH : 0 < H) (hW : 0 ≤ W)
    {y : P} (hy : y ∈ admissible x f) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ z in 𝓝 y, ∀ v : P, ‖v‖ ≤ 1 →
      squaredError R (responseAt x f a b z v) (responseAt x f a b y v) < η := by
  obtain ⟨d,hd,u,hu,hw⟩ := hy
  have sub : Tendsto (fun z => z-y) (𝓝 y) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 y)).sub_const y
  let F (z : P) := ∀ v : P, ‖v‖ ≤ 1 →
    squaredError R (responseAt x f a b (y+z) v) (responseAt x f a b y v) < η
  suffices h : ∀ᶠ z in 𝓝 (0:P), F z by
    filter_upwards [sub.eventually h] with z hz
    simpa only [F, add_sub_cancel] using hz
  apply normalized_eventually
  · intro v _
    simpa [squaredError, fieldError] using hη
  filter_upwards [response_uniform u he he' hab hd hH (add_nonneg hW hW) hη] with t ht
  intro k hk v hv
  let step (j : P) (hj : ‖j‖ ≤ 1) : Step R H (W+W) :=
    ⟨f.V j, f.g j, f.hv j, f.hg j, f.vb j hj, f.lip j hj,
      fun q hq => (f.gb j hj q hq).trans (le_add_of_nonneg_right hW)⟩
  have h := ht (step k hk) (step v hv)
  rw [movedResponse, hu, hw] at h
  simp only [responseAt, map_add, map_smul, ← add_assoc]
  exact h

theorem field_derivative_continuous (he : 0 < ε) (he' : ε ≤ 1)
    (hab : a^2+b^2 ≤ 1) (hH : 0 < H) (hW : 0 ≤ W)
    {y : P} (hy : y ∈ interior (admissible x f)) :
    ContinuousAt (fderiv ℝ (field x f a b)) y := by
  have h (z : P) (hz : z ∈ admissible x f) :
      ∀ v, ∀ᵐ p ∂diskMeasure R, fderiv ℝ (field x f a b) z v p =
      ∫ q in ball 0 R, responseAt x f a b z v p q := by
    obtain ⟨d,hd,u,hu,hw⟩ := hz
    exact (field_at x f z u hu hw he he' hab hd hH hW).2.1
  exact operator_tendsto (K := responseAt x f a b)
    (A := fderiv ℝ (field x f a b))
    (Filter.Eventually.mono (mem_interior_iff_mem_nhds.mp hy) h)
    (h y (interior_subset hy))
    (fun _ hη => local_error x f he he' hab hH hW (interior_subset hy) hη)

theorem field_c1 (he : 0 < ε) (he' : ε ≤ 1)
    (hab : a^2+b^2 ≤ 1) (hH : 0 < H) (hW : 0 ≤ W) :
    ContDiffOn ℝ 1 (field x f a b) (interior (admissible x f)) := by
  rw [show (1 : WithTop ℕ∞) = 0+1 by simp, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_interior,
    contDiffOn_zero]
  refine ⟨?_, by simp, fun _ hy =>
    (field_derivative_continuous x f he he' hab hH hW hy).continuousWithinAt⟩
  intro y hy
  obtain ⟨d,hd,u,hu,hw⟩ := interior_subset hy
  exact (field_at x f y u hu hw he he' hab hd hH hW).1.differentiableWithinAt

def planarField (y : P) := (field x f 1 0 y, field x f 0 1 y)

theorem planar_c1 (he : 0 < ε) (he' : ε ≤ 1) (hm : 0 < m) (hH : 0 < H) (hW : 0 ≤ W)
    (hr : ∀ p ∈ ball 0 R, 7/8 ≤ 1+ε*x.X p 0 ∧ 1+ε*x.X p 0 ≤ 5/4) :
    ContDiffAt ℝ 1 (planarField x f) 0 := by
  have h0 := admissible_nhds x f he he' hm hH hW hr
  exact ((field_c1 x f he he' (a := 1) (b := 0) (by norm_num) hH hW).prodMk
    (field_c1 x f he he' (a := 0) (b := 1) (by norm_num) hH hW)).contDiffAt
      (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr h0))

end Dust.Finite
#print axioms Dust.Finite.planar_c1
