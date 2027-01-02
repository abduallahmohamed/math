import Ring.PairCorrection
import Ring.CompactKernel

noncomputable section
open Dust.Clock Dust.Finite Set Real
namespace Dust.Spectral
variable {a : ℝ} {n : ℕ}
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

def coreRead (h : 1 < a) (j : ℤ) : frequency h j →L[ℝ] ℝ :=
  (Complex.reCLM.comp (readComplex h (1/3,0))).comp (frequency h j).subtypeL

lemma coreRead_apply (h : 1 < a) (j : ℤ) (X : frequency h j) :
    coreRead h j X = amplitude h X.val (1/3) := by
  change (readComplex h (1/3,0) X.val).re = _
  rw [readComplex_apply]
  rfl

def coreFree (ha : 1 < a-1) (hn : a ≤ 2*n) (j : ℤ) :=
  LinearMap.ker ((coreRead (show 1 < a by linarith) j).comp (correction ha hn j)).toLinearMap

def annularCorrection (ha : 1 < a-1) (hn : a ≤ 2*n) (j : ℤ) :=
  (correction ha hn j).comp (coreFree ha hn j).subtypeL

theorem annular_iff (ha : 1 < a-1) (hn : a ≤ 2*n) (j : ℤ) :
    PairCompact ha hn j ↔ IsCompactOperator (annularCorrection ha hn j) :=
  compact_kernel (correction ha hn j)
    ((coreRead (show 1 < a by linarith) j).comp (correction ha hn j))

theorem annular_zero (ha : 1 < a-1) (hn : a ≤ 2*n) (m : ℕ)
    (X : coreFree ha hn (1-(m:ℤ))) :
    let h : 1 < a := by linarith
    let V := (annularCorrection ha hn (1-(m:ℤ)) X).val
    ∀ x ∈ closedRegion (1/3), vectorValue h V x = 0 := by
  intro h V x hx
  have he : coreRead h (1-(m:ℤ)) (annularCorrection ha hn (1-(m:ℤ)) X) = 0 := X.property
  rw [coreRead_apply] at he
  obtain ⟨c,hc⟩ := correction_core ha hn m X.val
  have hz := hc (1/3) (by norm_num) le_rfl
  change amplitude h V (1/3) = _ at hz
  have hz' : amplitude h V (1/3) = 0 := he
  rw [hz] at hz'
  have h0 : c = 0 := (mul_eq_zero.mp hz').resolve_left (by positivity)
  have hp : PureMode h V (1-(m:ℤ)) := freq_pure h _ (annularCorrection ha hn (1-(m:ℤ)) X)
  have hv : Continuous (vectorValue h V) := (shape_c1 (lift_shape ha (V,diskDensity ha))).continuous
  let θ := (asC x).arg
  let z := fun r : ℝ => (r*cos θ,r*sin θ)
  have hs : Ioc (0:ℝ) (1/3) ⊆ {r | vectorValue h V (z r) = 0} := by
    intro r hr
    have hf : amplitude h V r = r^m / r * c := hc r hr.1 hr.2
    have ht : asC (vectorValue h V (z r)) = 0 := by
      change (asC ∘ vectorValue h V) (r*cos θ,r*sin θ) = _
      rw [hp r ⟨hr.1,by linarith [hr.2]⟩ θ,hf,h0,mul_zero,Complex.ofReal_zero,zero_mul]
    exact Prod.ext (congrArg Complex.re ht) (congrArg Complex.im ht)
  have hd := closure_minimal hs (isClosed_eq (hv.comp (show Continuous z by unfold z; fun_prop))
    continuous_const)
  rw [closure_Ioc (by norm_num : (0:ℝ) ≠ 1/3)] at hd
  have ht : ‖asC x‖ ∈ Icc (0:ℝ) (1/3) := by
    refine ⟨norm_nonneg _,?_⟩
    rw [asC_norm,rad]
    exact sqrt_le_iff.mpr ⟨by norm_num,hx⟩
  have hg : z ‖asC x‖ = x :=
    Prod.ext (Complex.norm_mul_cos_arg (asC x)) (Complex.norm_mul_sin_arg (asC x))
  have hh : vectorValue h V (z ‖asC x‖) = 0 := hd ht
  rwa [hg] at hh

end Dust.Spectral
