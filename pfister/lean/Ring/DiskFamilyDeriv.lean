import Ring.AverageDisk
import Ring.LabelField
import Ring.OrderBridge
import Ring.ArcChain
import Ring.ArcEval

noncomputable section
open Dust.Finite Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : ℝ} {x : E} {f : E → XY → ℝ}

theorem DiskFamily.lower (hs : 3/2 < s-1) (h : DiskFamily (show 1 < s by linarith) x f) :
    DiskFamily (show 1 < s-1 by linarith) x f := by
  let ha : 1 < s := by linarith
  let ht : 1 < s-1 := by linarith
  let T := lowerDisk ha ht (by linarith)
  obtain ⟨A,hA,hv⟩ := h
  refine ⟨T ∘ A,T.contDiff.contDiffAt.comp x hA,?_⟩
  filter_upwards [hv] with y hy
  intro z hz
  exact (lowerDisk_value ha ht (by linarith) (A y) hz).trans (hy z hz)

theorem DiskFamily.deriv (hs : 3/2 < s-1) (h : DiskFamily (show 1 < s by linarith) x f)
    (hf : ∀ᶠ y in 𝓝 x, ContDiff ℝ 1 (f y)) (i : Fin 2) :
    DiskFamily (show 1 < s-1 by linarith) x
      (fun y => labelDir (Finite.xy (Spectral.axes i)) (f y)) := by
  let ha : 1 < s := by linarith
  let ht : 1 < s-1 := by linarith
  let T := (restrictH ht).comp ((partialOp s i).comp (extendH ha))
  obtain ⟨A,hA,hv⟩ := h
  refine ⟨T ∘ A,T.contDiff.contDiffAt.comp x hA,?_⟩
  filter_upwards [hv,hf] with y hy hfy
  intro z hz
  have hd : Differentiable ℝ (diskValue ha (A y)) :=
    ((realAt_joint ha ht).comp ((contDiff_const (c := extendH ha (A y))).prodMk
      Finite.xy.symm.contDiff)).differentiable one_ne_zero
  have hr : Represents ha (extendH ha (A y)) (diskValue ha (A y)) :=
    realPlane_rep ha (A y).val
  have he := hr.label_dir ht hd i
  have hv' : partialOp s i (extendH ha (A y)) ∈ realPlane ht := by
    intro p
    rw [he p]
    rfl
  have eq : EqOn (diskValue ha (A y)) (f y) (closedRegion 2) := fun w hw => hy w hw
  have hder := (arc_uniqueDiff z hz).eq (hd z).hasFDerivAt.hasFDerivWithinAt
    ((hfy.differentiable one_ne_zero z).hasFDerivAt.hasFDerivWithinAt.congr eq (eq hz))
  change diskValue ht (restrictH ht (partialOp s i (extendH ha (A y)))) z = _
  rw [restrict_value ht hv' hz]
  change (Spectral.sobolevEmbed ht (partialOp s i (extendH ha (A y))) (Finite.xy.symm z)).re = _
  rw [he,Finite.xy.apply_symm_apply,Complex.ofReal_re,labelDir,labelDir,hder]

end Dust.Spectral.Spatial
