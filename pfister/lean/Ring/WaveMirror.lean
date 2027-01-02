import Ring.SymmetricOperator

noncomputable section
open Dust.Clock Dust.Finite Real Set
open scoped ComplexConjugate
namespace Dust.Spectral
variable {a : ℝ}
set_option maxHeartbeats 650000

lemma pure_mirror (ha : 1 < a-1) {k : ℤ} (V : DiskVector (show 1 < a by linarith)) :
    let h : 1 < a := by linarith
    PureMode h V k → Reflection h V := by
  intro h hv x hx
  have hc : Continuous (vectorValue h V) := (shape_c1 (lift_shape ha (V,diskDensity ha))).continuous
  let θ := (asC x).arg
  let z := fun r : ℝ => (r*cos θ,r*sin θ)
  let m := fun y : XY => (y.1,-y.2)
  have hm : Continuous m := continuous_fst.prodMk continuous_snd.neg
  have hz : Continuous z := by unfold z; fun_prop
  have hs : Ioc (0:ℝ) 2 ⊆ {r | vectorValue h V (m (z r)) = m (vectorValue h V (z r))} := by
    intro r hr
    have hh : asC (vectorValue h V (m (z r))) = conj (asC (vectorValue h V (z r))) := by
      have he : m (z r) = (r*cos (-θ),r*sin (-θ)) := by simp [m,z]
      change (asC ∘ vectorValue h V) (m (z r)) = conj ((asC ∘ vectorValue h V) (z r))
      rw [he,hv r hr (-θ),hv r hr θ,map_mul,map_zpow₀,Complex.conj_ofReal,conj_circleMap_zero]
    have h₁ := congrArg Complex.re hh
    have h₂ := congrArg Complex.im hh
    exact Prod.ext h₁ h₂
  have hd := closure_minimal hs (isClosed_eq (hc.comp (hm.comp hz)) (hm.comp (hc.comp hz)))
  rw [closure_Ioc (by norm_num : (0:ℝ) ≠ 2)] at hd
  have ht : ‖asC x‖ ∈ Icc (0:ℝ) 2 := by
    refine ⟨norm_nonneg _,?_⟩
    rw [asC_norm,rad]
    exact sqrt_le_iff.mpr ⟨by norm_num,hx⟩
  have he : z ‖asC x‖ = x :=
    Prod.ext (Complex.norm_mul_cos_arg (asC x)) (Complex.norm_mul_sin_arg (asC x))
  have hh : vectorValue h V (m (z ‖asC x‖)) = m (vectorValue h V (z ‖asC x‖)) := hd ht
  rw [he] at hh
  exact hh

theorem wave_mirror (ha : 1 < a-1) (k : ℤ) (V : DiskVector (show 1 < a by linarith)) :
    let h : 1 < a := by linarith
    Reflection h V → waveMap h k V ∈ mirrorDisk h := by
  intro h hv
  exact pure_mirror ha _ (wave_pure hv.sym_lap k)

lemma mirror_divide (h : 1 < a) (V : DiskVector h) (hv : Reflection h V) :
    clockDivide h V ∈ mirrorDisk h := by
  intro x hx
  rw [clockDivide_apply h _ (mirror_mem hx),clockDivide_apply h _ hx,hv x hx]
  simp [speedSq,rad]

lemma wave_divide (h : 1 < a) (k : ℤ) (V : DiskVector h) :
    waveMap h k (clockDivide h V) = clockDivide h (waveMap h k V) := by
  apply vectorValue_ext
  intro x hx
  have he (r : ℝ) (z : XY) : asC (r • z) = (r:ℂ) * asC z := by
    apply Complex.ext <;> simp [asC]
  have hh : asC (vectorValue h (waveMap h k (clockDivide h V)) x) =
      asC (vectorValue h (clockDivide h (waveMap h k V)) x) := by
    rw [waveMap_apply,waveMap_apply,wave_read h k _ hx,clockDivide_apply h _ hx,
      he,wave_read h k _ hx]
    have ht (θ : ℝ) : circleMap 0 1 θ ^ (-k) *
        asC (vectorValue h (clockDivide h V) (turnXY θ x)) =
        (((speedSq x)⁻¹:ℝ):ℂ) * (circleMap 0 1 θ ^ (-k) *
        asC (vectorValue h V (turnXY θ x))) := by
      rw [clockDivide_apply h _ (diskTurn_inside θ hx),he,speedSq,rad_turnXY]
      exact mul_left_comm _ _ _
    simp_rw [ht]
    rw [intervalIntegral.integral_const_mul,mul_left_comm]
  have h₁ := congrArg Complex.re hh
  have h₂ := congrArg Complex.im hh
  exact Prod.ext h₁ h₂

end Dust.Spectral
