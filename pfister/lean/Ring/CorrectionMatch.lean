import Ring.DoublePrimitive
import Ring.PolarLift
import Ring.JetRead
import Ring.OuterPrimitive
noncomputable section
open Dust.Clock Dust.Finite Set Real
namespace Dust.Spectral
variable {a : ℝ} {n : ℕ}
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

lemma amplitude_diff (h : 1 < a) (N : ℕ) (hN : 1 < a-N) (V : DiskVector h) :
    ContDiff ℝ N (amplitude h V) := by
  have hd : ContDiff ℝ N (diskValue h V.1) :=
    Complex.reCLM.contDiff.comp ((embed_finite N hN (extendH h V.1)).comp Finite.xy.symm.contDiff)
  exact hd.comp (contDiff_id.prodMk contDiff_const)

theorem correction_match (ha : 1 < a-1) (hn : a ≤ 2*n) (N m : ℕ)
    (X : coreFree ha hn (1-(m:ℤ))) (u : JetData N) :
    let h : 1 < a := by linarith
    let V := (annularCorrection ha hn (1-(m:ℤ)) X).val
    (∀ t ∈ Icc (0:ℝ) 2, (jetPrimitive N).val u t = amplitude h X.val.val t) →
    ∀ x ∈ closedRegion 2, asC (vectorValue h V x) =
      ((doublePrimitive N m).val u (softRad x):ℂ) * circleMap 0 1 (asC x).arg ^ (1-(m:ℤ)) := by
  intro h V hu x hx
  rcases le_total (rad x) (1/3) with hr|hr
  · have hm : x ∈ closedRegion (1/3) := (sqrt_le_iff.mp hr).2
    have hz : vectorValue h V x = 0 := annular_zero ha hn m X x hm
    rw [hz,double_zero N m u _ (softRad_pos x) (softRad_le x hr)]
    simp [asC]; rfl
  have hm : rad x ∈ Icc (1/3:ℝ) 2 := ⟨hr,sqrt_le_iff.mpr ⟨by norm_num,hx⟩⟩
  have he : (rad x * cos (asC x).arg, rad x * sin (asC x).arg) = x := by
    rw [← asC_norm]
    exact Prod.ext (Complex.norm_mul_cos_arg (asC x)) (Complex.norm_mul_sin_arg (asC x))
  have hp : PureMode h V (1-(m:ℤ)) := freq_pure h _ (annularCorrection ha hn _ X)
  have ht := hp (rad x) ⟨by linarith,hm.2⟩ (asC x).arg
  rw [Function.comp_apply,he] at ht
  rw [ht,softRad_eq x hr,double_formula N m u _ hu _ hm]
  unfold V
  rw [annular_formula ha hn m X hm]

end Dust.Spectral
