import Ring.MirrorDerivative
import Ring.GraphConverse

noncomputable section
open Dust.Finite Dust.Clock Set
namespace Dust.Spectral
variable {a : ℝ} {n : ℕ}
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 2048

lemma mirror_clock (h : 1 < a) (V : DiskVector h) (hv : Reflection h V) :
    clockTimes h V ∈ mirrorDisk h := by
  intro x hx
  rw [clockTimes_apply h _ (mirror_mem hx),clockTimes_apply h _ hx,hv x hx]
  simp [speedSq,rad]

lemma mirror_horizontal (h : 1 < a) : horizontal h ∈ mirrorDisk h := by
  intro x hx
  rw [horizontal_apply h (mirror_mem hx),horizontal_apply h hx]
  simp

theorem graph_range (ha : 1 < a-2) (hn : a ≤ 2*n) :
    let h : 1 < a := by linarith
    ∀ z : motionGraph h × ℝ, diskResult h (graphOperator ha hn z).1 ∈ mirrorDisk h := by
  intro h z
  exact (mirrorDisk h).sub_mem ((mirrorDisk h).add_mem
    (mirror_clock h z.1.val.2 z.1.property.2.1)
    (mirror_gravity (show 1 < a-1 by linarith) hn z.1.val.1 z.1.property.1))
    ((mirrorDisk h).smul_mem z.2 (mirror_horizontal h))

def symmetricOperator (ha : 1 < a-2) (hn : a ≤ 2*n) :
    let h : 1 < a := by linarith
    (motionGraph h × ℝ) →L[ℝ] (mirrorDisk h × ℝ) :=
  let h : 1 < a := by linarith
  let L := graphOperator ha hn
  let first := (outputMap h).comp ((ContinuousLinearMap.fst ℝ (DiskOutput h) ℝ).comp L)
  (first.codRestrict (mirrorDisk h) (graph_range ha hn)).prod
    ((ContinuousLinearMap.snd ℝ (DiskOutput h) ℝ).comp L)

theorem symmetric_injective (ha : 1 < a-2) (hn : a ≤ 2*n) :
    Function.Injective (symmetricOperator ha hn) := by
  intro x y he
  apply graph_injective ha hn
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  exact Prod.ext (congrArg Subtype.val h₁) h₂

end Dust.Spectral
