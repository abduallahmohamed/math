import Ring.FallBase
noncomputable section
open Dust.Finite Dust.Clock Dust.RelMotion Real Set Filter Topology
open scoped ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 1800000
variable {δ ε t : ℝ} {W V : XY → XY} {H : XY → Tensor} {f : Dust.Fields}

variable {U : Metric}
variable (h : ChartFields δ ε t W (sectionVelocity W) H f)
  (hd : 0 < δ) (he : ε ∈ Ioc (0:ℝ) (1/24)) (hw : BaselineChart W)
  (hc : CurrentRegular f) (hs : AxialFields f)
  (hg : ∀ y i j, f.g y i j = RelMotion.flat i j + δ^2 * U y i j)
  (hu : ∀ i j, Differentiable ℝ (fun y => U y i j))
  (hp : ∀ x (v : Vec), v 0 = 0 → v ≠ 0 → 0 < pairing (f.g x) v v)
include h hd he hw hc hs hg hu hp


theorem ChartFields.free_fall (hi : ∀ i j, ContDiff ℝ ∞ (fun x => f.gi x i j))
    (hm : ∀ a, rad a < 1 → MotionResidual δ ε W f U a = 0) :
    ∀ x ∈ f.support, ∀ i, f.acceleration i x = 0 := by
  intro x hx i
  have hz : IsClosed {y | f.acceleration i y = 0} :=
    isClosed_eq (accel_continuous hc hi i) continuous_const
  refine closure_minimal (s:={y | 0 < f.rho y}) ?_ hz hx
  intro y hy
  obtain ⟨a,θ,ha,rfl⟩ := (h.spatial.interior y).mp hy
  have hb : ∀ᶠ z in 𝓝 (atMeridian ε W a), z ∈ f.support := by
    filter_upwards [hc.density.continuous.continuousAt.eventually
      (lt_mem_nhds (h.base_occupied ha))] with z hzn
    exact subset_closure (show z ∈ {x | 0 < f.rho x} from hzn)
  have heq : cylinder ![1 + ε * (deform W a).1,ε * (deform W a).2] θ =
      spin θ (atMeridian ε W a) := base_spin ε W ![a.1,a.2,θ]
  have hl : liftSpin θ 0 = 0 := by
    ext j
    fin_cases j <;> simp [liftSpin,spacePart,spin,xy,rotation]
  have he' := accel_spin hc hs θ hb
  rw [h.fall_base hd he hw hc hs hg hu hp ha (hm a ha),hl] at he'
  rw [heq]
  exact congrFun he' i

theorem ChartFields.star_of_motion (hi : ∀ i j, ContDiff ℝ ∞ (fun x => f.gi x i j))
    (ht : ∀ x, f.g x 0 0 < 0)
    (hm : ∀ a, rad a < 1 → MotionResidual δ ε W f U a = 0)
    (hr : ∀ x i j, f.reducedRic i j x = 8 * π * f.traceReverse f.stress i j x)
    (hz : f.contracted = 0) (ho : f.Isolated) : ∃ T, Star f T :=
  h.star hd he hw hc hs hi ht hp (h.free_fall hd he hw hc hs hg hu hp hi hm) hr hz ho
end Dust.Spectral
