import Ring.FiniteReduction

noncomputable section
open Dust.Clock Dust.Finite Set
namespace Dust.Spectral
variable {a : ℝ} {n : ℕ}
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

lemma radial_normal (ha : 1 < a-1) (hn : a ≤ 2*n)
    (V : DiskVector (show 1<a by linarith)) :
    let h : 1 < a := by linarith
    Reflection h V → waveMap h 1 V = V → normalGravity ha hn V = -V := by
  intro h hv he
  have hp : PureMode h V 1 := he ▸ (show PureMode h (waveMap h 1 V) 1 from wave_pure hv.sym_lap 1)
  have hm : Reflection h (normalGravity ha hn V) := normal_mirror ha hn V hv
  have hg := normal_commute ha hn 1 V hv
  rw [show (2:ℤ)-1 = 1 by norm_num,he] at hg
  have hq : PureMode h (normalGravity ha hn V) 1 := by
    have ht : PureMode h (waveMap h 1 (normalGravity ha hn V)) 1 := wave_pure hm.sym_lap 1
    rwa [hg] at ht
  rw [← neg_one_smul ℝ V]
  apply pure_scale ha hq hp
  intro r hr
  have hf := congrArg Complex.re (disk_radial_force ha hn V hp r hr)
  rw [sampleMap_apply] at hf
  simp only [encode,Complex.sub_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,
    Complex.ofReal_im,zero_mul,mul_zero,sub_zero] at hf
  have hs : speedSq (r,0) = p normalizedWeight r := by
    simp [speedSq,rad,Real.sqrt_sq hr.1.le]
  have hnz : p normalizedWeight r ≠ 0 := (normalizedWeight_spec.1.p_pos hr.1).ne'
  unfold amplitude
  rw [normal_apply,gravityMap_apply,clockDivide_apply h _ (axis_mem hr),Prod.smul_fst,
    smul_eq_mul,hf,hs]
  unfold amplitude
  push_cast
  field_simp

lemma radial_graph (h : 1 < a) (V : DiskVector h) (hv : Reflection h V)
    (he : waveMap h 1 V = V) : (V,-V) ∈ motionGraph h := by
  refine ⟨hv,(mirrorDisk h).neg_mem hv,fun j => ?_⟩
  change waveMap h j (-V) = (-((j:ℝ)^2)) • waveMap h j V
  rw [map_neg]
  by_cases hj : j = 1
  · subst j
    simp
  have hz := wave_twice_disk h j 1 V
  rw [he,ite_eq_right hj] at hz
  rw [hz,neg_zero,smul_zero]

theorem radial_range (ha : 1 < a-2) (hn : a ≤ 2*n) :
    let h : 1 < a := by linarith
    ∀ (Y : mirrorDisk h) (c : ℝ), waveMap h 1 Y.val = Y.val →
      ∃ z, symmetricOperator ha hn z = (Y,c) := by
  intro h Y c hy
  let b : 1 < a-1 := by linarith
  let V := clockDivide h Y.val
  have hv : Reflection h V := mirror_divide h _ Y.property
  have he : waveMap h 1 V = V := by unfold V; rw [wave_divide,hy]
  let z : motionGraph h := ⟨(V,-V),radial_graph h V hv he⟩
  apply adjust_center ha hn Y c ((-(1/2:ℝ)) • z,0)
  apply Subtype.ext
  change clockTimes h ((-(1/2:ℝ)) • -V) +
    diskResult h (gravityMap b hn ((-(1/2:ℝ)) • V)) - (0:ℝ) • horizontal h = Y.val
  rw [zero_smul,sub_zero]
  apply (clockEquiv h).symm.injective
  change clockDivide h (_ + _) = V
  rw [map_add,show clockDivide h (clockTimes h ((-(1/2:ℝ)) • -V)) = _ from
    (clockEquiv h).symm_apply_apply _,← normal_apply b hn,map_smul,radial_normal b hn V hv he]
  module

end Dust.Spectral
