import Ring.FiniteFrechet

noncomputable section
open MeasureTheory Real Set Metric Filter Topology
namespace Dust.Finite
open Dust.Force

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {ε R m W H : ℝ} (x : Base ε R m W) (f : Family P R H W)

/-- Canonical L² representative of the projected force on its domain.
The fallback value outside that domain is irrelevant near admissible points. -/
def field (a b : ℝ) (y : P) : Lp ℝ 2 (diskMeasure R) := by
  classical
  let u := fun p => ∫ q in ball 0 R, perturbed x f a b y p q
  exact if h : MemLp u 2 (diskMeasure R) then h.toLp _ else 0

def responseAt (a b : ℝ) (y v : P) : DiskKernel :=
  linearResponse ε a b (x.X + f.V y) (x.w + f.g y) (f.V v) (f.g v)

theorem field_at {a b d : ℝ} (y : P) (z : Base ε R d (W+W))
    (hz : z.X = x.X + f.V y) (hw : z.w = x.w + f.g y)
    (he : 0 < ε) (he' : ε ≤ 1) (hab : a^2+b^2 ≤ 1) (hd : 0 < d) (hH : 0 < H) (hW : 0 ≤ W) :
    DifferentiableAt ℝ (field x f a b) y ∧
    (∀ v, ∀ᵐ p ∂diskMeasure R, fderiv ℝ (field x f a b) y v p =
      ∫ q in ball 0 R, responseAt x f a b y v p q) ∧
    (∀ᵐ p ∂diskMeasure R, field x f a b y p = ∫ q in ball 0 R, perturbed x f a b y p q) := by
  let g : Family P R H (W+W) :=
    ⟨f.V, f.g, f.hv, f.hg, f.vb, f.lip,
      fun v hv q hq => (f.gb v hv q hq).trans (le_add_of_nonneg_right hW)⟩
  obtain ⟨F,A,hF,hA,hD⟩ := finite_frechet z g he he' hab hd hH (add_nonneg hW hW)
  have hshift : Tendsto (fun t : P => t - y) (𝓝 y) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 y)).sub_const y
  have trans (t : P) : perturbed z g a b (t-y) = perturbed x f a b t := by
    simp only [perturbed, g, hz, hw, map_sub, add_assoc, add_sub_cancel]
  have eq : ∀ᶠ t in 𝓝 y, field x f a b t = F (t-y) := by
    filter_upwards [hshift.eventually hF, hshift.eventually
      (nearby_integrable z g he he' hab hd hH (add_nonneg hW hW))] with t ht hu
    rw [trans t] at ht hu
    have hm := hu.2
    apply Lp.ext
    simp only [field, dite_eq_left hm]
    exact hm.coeFn_toLp.trans (Filter.EventuallyEq.symm ht)
  have hder : HasFDerivAt (field x f a b) A y := by
    rw [hasFDerivAt_iff_tendsto] at hD ⊢
    apply (hD.comp hshift).congr'
    filter_upwards [eq] with t ht
    simp only [Function.comp_apply, ht, eq.self_of_nhds, sub_zero, sub_self]
  refine ⟨hder.differentiableAt, ?_, ?_⟩
  · intro v
    rw [hder.fderiv]
    simpa only [differential, responseAt, g, hz, hw] using hA v
  · rw [eq.self_of_nhds]
    have h := hshift.eventually hF |>.self_of_nhds
    rw [trans y] at h
    exact h
end Dust.Finite
#print axioms Dust.Finite.field_at
