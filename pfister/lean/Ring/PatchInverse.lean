import Ring.PatchResolvent
import Ring.PatchDet
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 280000

open Filter Topology
variable {s : ℝ}

variable {r : ℝ} {hs : 3/2 < s} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E}


theorem LocalPatch.reciprocal {f : E → Space → ℝ} (hf : LocalPatch hs 0 r x f)
    (hr : 1 ≤ r) (h0 : f x = -1) : LocalPatch hs 0 r x (fun y p => (f y p)⁻¹) := by
  obtain ⟨A,ha,hA⟩ := hf
  obtain ⟨U,_,hU⟩ := localPatch_one hs hr x
  have hc : Patch hs 0 r (A x) (-1) := h0 ▸ hA.self_of_nhds
  obtain ⟨T,ht,hz,hT⟩ := patch_multiplier hs
  let M := fun y => T (A y - A x)
  have hm : ContDiffAt ℝ ∞ M x := ht.contDiffAt.comp x (ha.sub contDiffAt_const)
  have hsmall : ‖M x‖ < 1 := by simp [M,hz]
  refine ⟨fun y => Bootstrap.solve (M y) (-U x),
    Bootstrap.solve_contDiffAt hm contDiffAt_const hsmall,?_⟩
  filter_upwards [hA,hm.continuousAt.norm.eventually (gt_mem_nhds hsmall)] with y hy h
  exact patch_resolvent hs hy hc hU.self_of_nhds hT (Bootstrap.solve_eq h (-U x))

theorem patch_inverse {G : E → Space → Tensor} (hr : 1 ≤ r)
    (hG : ∀ i j, LocalPatch hs 0 r x (fun y p => G y p i j))
    (h0 : ∀ p, (G x p).det = -1) (i j : Index) :
    LocalPatch hs 0 r x (fun y p => (G y p)⁻¹ i j) := by
  have h := (patch_det hr hG).reciprocal hr (funext h0)
  apply (h.mul (patch_adjugate hr hG i j)).congr
  filter_upwards with y
  funext p
  simp only [Pi.mul_apply,Matrix.inv_def,Matrix.smul_apply,Ring.inverse_eq_inv,smul_eq_mul]

end Dust.Spectral.Spatial
