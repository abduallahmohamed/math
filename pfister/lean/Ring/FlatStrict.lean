import Ring.ResidualRange
import Ring.FlatSmooth
import Ring.LinearInverse
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

noncomputable section
open Filter Topology Asymptotics
namespace Dust.Spectral
variable {a : ℝ} {n : ℕ}
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096

def forgetMirror (h : 1 < a) (y : mirrorDisk h × ℝ) : DiskOutput h × ℝ := (y.1.val,y.2)

theorem symmetric_strict (ha : 1 < a-2) (hn : a ≤ 2*n) :
    let h : 1 < a := by linarith
    ∃ F : (motionGraph h × ℝ) → mirrorDisk h × ℝ,
      flatResidual ha hn =ᶠ[𝓝 0] forgetMirror h ∘ F ∧
      F 0 = 0 ∧ HasStrictFDerivAt F (symmetricOperator ha hn) 0 := by
  classical
  intro h
  let f := flatResidual ha hn
  let F := fun z => if hy : diskResult h (f z).1 ∈ mirrorDisk h then
      (⟨diskResult h (f z).1,hy⟩, (f z).2) else (0 : mirrorDisk h × ℝ)
  have he : f =ᶠ[𝓝 0] forgetMirror h ∘ F := by
    filter_upwards [flatResidual_range ha hn] with z hz
    change diskResult h (f z).1 ∈ mirrorDisk h at hz
    simp only [Function.comp_apply,F,dite_eq_left hz]
    rfl
  refine ⟨F,he,?_,?_⟩
  · have hz := he.eq_of_nhds.symm.trans (flatResidual_zero ha hn)
    have h₁ := congrArg Prod.fst hz
    have h₂ := congrArg Prod.snd hz
    exact Prod.ext (Subtype.ext h₁) h₂
  have hd := ((flatResidual_smooth ha hn).hasStrictFDerivAt
    (flatResidual_deriv ha hn) one_ne_zero).congr_of_eventuallyEq he
  rw [hasStrictFDerivAt_iff_isLittleO,isLittleO_iff] at hd ⊢
  exact hd

end Dust.Spectral
