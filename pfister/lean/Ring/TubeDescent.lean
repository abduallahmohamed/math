import Ring.RevolveDescent
import Ring.TubeMotion
import Ring.TubeMatter
import Ring.BranchLimits
noncomputable section
open Dust.Finite Dust.Clock MeasureTheory Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 430000
variable {s ε : ℝ} {Y : XY → XY}

variable {r : ℝ} {hs : 3/2 < s-1} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {u : E → Motion hs} {W : E → XY → XY}

theorem tube_descent (he : ε ∈ Ioc (0:ℝ) (1/24)) (hy : BaselineChart (W x))
    (hu : LocalMotion hs r x u)
    (hw : ∀ᶠ y in 𝓝 x, ∀ z, 3 < rad z → W y z = 0)
    (hm : ∀ᶠ y in 𝓝 x, ∀ p, movedPoint (canonicalChart hs) (u y) p =
      revolve ε (deform (W y)) (revolve ε (undo (W x)) p)) :
    TubeLabels hs x u ε W := by
  have ho (p : XY) (hp : 3 < rad p) : deform (W x) p = p := by simp [deform,hy.outside p hp]
  have hl := revolve_left he hy.small.left ho
  have hr := revolve_left he hy.small.right (fun p hp => show undo (W x) p = p by
    simpa only [ho p hp] using hy.small.left p)
  have ht : Tendsto u (𝓝 x) (𝓝 0) := hu.2.1 ▸ hu.1.continuousAt.tendsto
  let K := ‖sobolevEmbed (show 3/2 < s by linarith)‖
  have hd : ∀ᶠ v : Motion hs in 𝓝 0, K * ‖v‖ < 1/2 :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by norm_num)
  filter_upwards [hm,hw,ht.eventually hd,ht.eventually (moved_regular (canonicalChart hs))]
    with y h h0 hk hb
  refine ⟨?_,h0,h⟩
  have eq : movedPoint (canonicalChart hs) (u y) ∘ revolve ε (deform (W x)) =
      revolve ε (deform (W y)) := by
    funext p
    rw [Function.comp_apply,h,hl p]
  apply revolve_descent he (fun p hp => by simp [deform,h0 p hp]) _ (eq ▸
    hb.1.comp (show Function.Bijective (revolve ε (deform (W x))) from ⟨hl.injective,hr.surjective⟩))
  intro p hp
  have hp' := inside_of_fixed hy.small.left.injective ho hp
  let q := deform (W x) p
  have hq : 1/2 < 1 + ε * q.1 := by
    have hsq := Real.sq_sqrt (show 0 ≤ q.1^2+q.2^2 by positivity)
    change rad q ^ 2 = _ at hsq
    have hn : 0 ≤ rad q := Real.sqrt_nonneg _
    change rad q ≤ 3 at hp'
    have ha : -3 ≤ q.1 := by nlinarith [sq_nonneg q.2]
    nlinarith [he.1,he.2]
  let a := cylinder ![1 + ε * q.1, ε * q.2] 0
  have ha := congrFun eq (cylinder ![1 + ε * p.1, ε * p.2] 0)
  rw [Function.comp_apply,revolve_cylinder he.1 _ _ (scaled_positive he hp),
    revolve_cylinder he.1 _ _ (scaled_positive he hp)] at ha
  have hz : 1 + ε * q.1 + (canonicalChart hs).u (u y) a 0 = 1 + ε * (deform (W y) p).1 := by
    simpa [movedPoint,cylinder,a,q] using congrFun ha 0
  have hlower := (norm_le_pi_norm ((canonicalChart hs).u (u y) a) 0).trans_lt
    ((chart_uniform hs (u y) a).trans_lt hk)
  rw [Real.norm_eq_abs] at hlower
  linarith [(abs_lt.mp hlower).1]

end Dust.Spectral.Spatial
