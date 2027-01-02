import Ring.ForceCancel
noncomputable section
open Dust.Finite Dust.Clock Dust.RelMotion Real Set Filter Topology
open scoped ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 1800000
variable {δ ε t : ℝ} {W V : XY → XY} {H : XY → Tensor} {f : Dust.Fields}


theorem ChartFields.momentum_global (h : ChartFields δ ε t W V H f)
    (hd : 0 < δ) (hs : AxialFields f) :
    ∀ x ∈ f.support, pairing (f.g x) (f.u x) (axial x) = δ * √(t/ε) := by
  obtain ⟨T,hx,_,_,ht⟩ := h.matter.2.2
  intro x hh
  obtain ⟨a,θ,ha,rfl⟩ := (ht f h.density x).mp hh
  have hb := (ht f h.density (T.point a 0)).mpr ⟨a,0,ha,rfl⟩
  rw [← spin_base T a θ,hs.flow θ _ hb,axial_spin,hs.metric]
  exact (h.momentum hd hx).2 a ha

theorem accel_continuous (hc : CurrentRegular f)
    (hi : ∀ i j, ContDiff ℝ ∞ (fun x => f.gi x i j)) (i : Index) :
    Continuous (f.acceleration i) := by
  have hp {g : Space → ℝ} (hg : ContDiff ℝ ∞ g) (j : Index) : Continuous (partialD j g) :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have hΓ (a b c : Index) : Continuous (f.Γ a b c) := by
    unfold Dust.Fields.Γ
    apply Continuous.div_const
    apply continuous_finsetSum
    intro l _
    exact (hi _ _).continuous.mul (((hp (hc.metric _ _) _).add (hp (hc.metric _ _) _)).sub
      (hp (hc.metric _ _) _))
  unfold Dust.Fields.acceleration
  apply continuous_finsetSum
  intro b _
  exact (hc.velocity b).continuous.mul ((hp (hc.velocity i) b).add
    (continuous_finsetSum _ fun c _ => (hΓ _ _ _).mul (hc.velocity c).continuous))

variable {U : Metric}
variable (h : ChartFields δ ε t W (sectionVelocity W) H f)
  (hd : 0 < δ) (he : ε ∈ Ioc (0:ℝ) (1/24)) (hw : BaselineChart W)
  (hc : CurrentRegular f) (hs : AxialFields f)
  (hg : ∀ y i j, f.g y i j = RelMotion.flat i j + δ^2 * U y i j)
  (hu : ∀ i j, Differentiable ℝ (fun y => U y i j))
  (hp : ∀ x (v : Vec), v 0 = 0 → v ≠ 0 → 0 < pairing (f.g x) v v)
include h hd he hw hc hs hg hu hp

theorem ChartFields.fall_base {a : XY} (ha : rad a < 1)
    (hm : MotionResidual δ ε W f U a = 0) :
    (fun i => f.acceleration i (atMeridian ε W a)) = 0 := by
  let x := atMeridian ε W a
  have hx : ∀ᶠ y in 𝓝 x, y ∈ f.support := by
    filter_upwards [hc.density.continuous.continuousAt.eventually
      (lt_mem_nhds (h.base_occupied ha))] with y hy
    exact subset_closure (show y ∈ {x | 0 < f.rho x} from hy)
  obtain ⟨ho,hk⟩ := accel_orthogonal hc hs (hx.mono fun y hy => (h.clocks hs y hy).2)
    (hx.mono fun y hy => h.momentum_global hd hs y hy)
  obtain ⟨h1,h3⟩ := h.projected_fall hd he hw hc hs hg hu ha hm
  have hv := h.path_vector hd he hw ha.le
  have hr : 0 < radiusAt ε W a := meridian_positive hw he (by linarith)
  obtain ⟨hf,hn⟩ := h.clocks hs x hx.self_of_nhds
  apply free_fall_rank (Z:=ε * (deform W a).2) hr (hc.symm x) (hp x) hn hf ho hk
  · rw [congrFun hv 1,Pi.smul_apply,smul_eq_mul,sub_eq_zero.mp h1]
    ring
  · rw [congrFun hv 3,Pi.smul_apply,smul_eq_mul,sub_eq_zero.mp h3]
    ring
end Dust.Spectral
