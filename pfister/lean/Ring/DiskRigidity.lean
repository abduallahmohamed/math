import Ring.DiskKernel

noncomputable section
open Dust.Finite Dust.Clock Set Real
namespace Dust.Spectral
variable {a : ℝ} {n : ℕ}
set_option maxHeartbeats 750000

lemma mode_constant (ha : 1 < a-1) (V : DiskVector (show 1 < a by linarith)) {k : ℤ} {c : ℝ} :
    let h : 1 < a := by linarith
    PureMode h V k → (∀ r ∈ Ioc (0:ℝ) 2, amplitude h V r = c) →
    (c = 0 ∨ k = 0) → ∀ x ∈ closedRegion 2, vectorValue h V x = (c,0) := by
  intro h hv he hk x hx
  have hc : Continuous (vectorValue h V) := (shape_c1 (lift_shape ha (V,diskDensity ha))).continuous
  let θ := (asC x).arg
  let z := fun r : ℝ => (r*cos θ,r*sin θ)
  have hs : Ioc (0:ℝ) 2 ⊆ {r | vectorValue h V (z r) = (c,0)} := by
    intro r hr
    have hh : asC (vectorValue h V (z r)) = (c:ℂ) := by
      change (asC ∘ vectorValue h V) (z r) = _
      unfold z
      rw [hv r hr θ,he r hr]
      rcases hk with hh | hh <;> simp [hh]
    exact Prod.ext (congrArg Complex.re hh) (congrArg Complex.im hh)
  have hd := closure_minimal hs (isClosed_eq (hc.comp (show Continuous z by unfold z; fun_prop))
    continuous_const)
  rw [closure_Ioc (by norm_num : (0:ℝ) ≠ 2)] at hd
  have ht : ‖asC x‖ ∈ Icc (0:ℝ) 2 := by
    refine ⟨norm_nonneg _,?_⟩
    rw [asC_norm,rad]
    exact sqrt_le_iff.mpr ⟨by norm_num,hx⟩
  have hz : z ‖asC x‖ = x :=
    Prod.ext (Complex.norm_mul_cos_arg (asC x)) (Complex.norm_mul_sin_arg (asC x))
  have hh : vectorValue h V (z ‖asC x‖) = (c,0) := hd ht
  rwa [hz] at hh

lemma disk_zero {h : 1 < a} {V : DiskVector h}
    (hz : ∀ x ∈ closedRegion 2, vectorValue h V x = (0,0)) : V = 0 := by
  apply vectorValue_ext
  intro x hx
  rw [hz x hx]
  simp [vectorValue,diskValue]

theorem disk_pair_rigidity (ha : 1 < a-1) (hn : a ≤ 2*n)
    (X Y : DiskVector (show 1 < a by linarith)) {m : ℕ} (hm : 1 ≤ m) :
    let h : 1 < a := by linarith
    PureMode h X (1-(m:ℤ)) → PureMode h Y (1+(m:ℤ)) →
    (∀ r ∈ Ioc (0:ℝ) 2, sampleMap h (r,0) (gravityLinear ha hn X) =
      ((p normalizedWeight r*((1+(m:ℝ))^2*amplitude h Y r):ℝ):ℂ)) →
    (∀ r ∈ Ioc (0:ℝ) 2, sampleMap h (r,0) (gravityLinear ha hn Y) =
      ((p normalizedWeight r*((1-(m:ℝ))^2*amplitude h X r):ℝ):ℂ)) →
    Y = 0 ∧ (m ≠ 1 → X = 0) ∧
      ∀ x ∈ closedRegion 2, vectorValue h X x = (amplitude h X 2,0) := by
  intro h hx hy hl hh
  have he := disk_pair_kernel ha hn X Y hm hx hy hl hh
  have hz := mode_constant ha Y hy (fun r hr => (he r ⟨hr.1.le,hr.2⟩).2) (Or.inl rfl)
  have hc := mode_constant ha X hx (fun r hr => (he r ⟨hr.1.le,hr.2⟩).1)
    (by by_cases ht : m = 1 <;> simp [ht])
  refine ⟨disk_zero hz,fun ht => disk_zero (by simpa [ht] using hc),?_⟩
  rw [← (he 2 ⟨by norm_num,le_rfl⟩).1] at hc
  exact hc

theorem disk_radial_kernel (ha : 1 < a-1) (hn : a ≤ 2*n)
    (X : DiskVector (show 1 < a by linarith)) :
    let h : 1 < a := by linarith
    PureMode h X 1 →
    (∀ r ∈ Ioc (0:ℝ) 2, sampleMap h (r,0) (gravityLinear ha hn X) =
      ((p normalizedWeight r * amplitude h X r:ℝ):ℂ)) → X = 0 := by
  intro h hx he
  apply disk_zero
  apply mode_constant ha X hx _ (Or.inl rfl)
  intro r hr
  have hh := Complex.ofReal_injective ((disk_radial_force ha hn X hx r hr).symm.trans (he r hr))
  exact (mul_eq_zero.mp (show p normalizedWeight r * amplitude h X r = 0 by linarith)).resolve_left
    (normalizedWeight_spec.1.p_pos hr.1).ne'

end Dust.Spectral
