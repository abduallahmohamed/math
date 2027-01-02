import Ring.ShiftRhs
import Ring.ZoomTube
noncomputable section
open Dust.Finite Filter Topology
open scoped ContDiff
namespace Dust.Spectral.Spatial
variable {r : ℝ}
set_option maxHeartbeats 900000

private theorem partial_difference {f g : Space → ℝ} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) (i : Index) :
    partialD i (fun q => f q - g q) = fun q => partialD i f q - partialD i g q := by
  funext x
  unfold partialD
  change fderiv ℝ (f-g) x _ = _
  rw [fderiv_sub (hf.differentiable one_ne_zero x) (hg.differentiable one_ne_zero x)]
  rfl

theorem lap_difference {f g : Space → ℝ} (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) (x : Space) :
    spaceLap (fun q => f q - g q) x = spaceLap f x - spaceLap g x := by
  unfold spaceLap
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [partial_difference (hf.of_le (by norm_num)) (hg.of_le (by norm_num))]
  have hd {u : Space → ℝ} (h : ContDiff ℝ 2 u) : ContDiff ℝ 1 (partialD i.succ u) :=
    (h.fderiv_right (by norm_num)).clm_apply contDiff_const
  rw [partial_difference (hd hf) (hd hg)]

theorem shift_difference (χ : ShiftCut r) (p : Space) {ρ : ℝ} (hρ : 0 < ρ)
    {δ : ℝ} {H M : Metric}
    (hg : ∀ i j, ContDiff ℝ 2 (fun q => H q i j))
    (he : ∀ x i j, spaceLap (fun z => zoom p ρ H z i j) x =
      zoomRhs δ (zoom p ρ H) M x i j) :
    ∀ᶠ t in 𝓝 (0 : Space), ∀ x i j,
      let P := shiftPoint χ (ρ⁻¹ • t)
      spaceLap (shiftDiff χ p ρ (fun q => H q i j) t) x =
        shiftRhs χ (ρ⁻¹ • t) δ (zoom p ρ H ∘ P) (M ∘ P) x i j -
          zoomRhs δ (zoom p ρ H) M x i j := by
  have ht : Tendsto (fun t : Space => ρ⁻¹ • t) (𝓝 0) (𝓝 0) := by
    have h : Continuous (fun t : Space => ρ⁻¹ • t) := by fun_prop
    simpa using h.tendsto 0
  filter_upwards [ht.eventually (shift_denominator χ)] with t hn
  intro x i j P
  have hd (a b : Index) : ContDiff ℝ 2 (fun z => zoom p ρ H z a b) :=
    (hg a b).comp (f:=fun z : Space => p + ρ • z) (by fun_prop)
  have hp : ContDiff ℝ 2 P := contDiff_id.add
    ((χ.hd.of_le (by simp)).smul contDiff_const)
  have hq : shiftDiff χ p ρ (fun q => H q i j) t =
      fun z => zoom p ρ H (P z) i j - zoom p ρ H z i j := by
    funext z
    simp only [shiftDiff,P,zoom,shiftPoint,smul_add,← add_assoc]
    rw [smul_comm ρ (χ.val z),smul_inv_smul₀ hρ.ne']
  have Hc : ContDiff ℝ 2 (fun z => zoom p ρ H (P z) i j) := (hd i j).comp hp
  rw [hq,lap_difference Hc (hd i j),he]
  exact congrArg (fun a => a - zoomRhs δ (zoom p ρ H) M x i j)
    (shift_rhs_eq χ hn hd he x i j)

end Dust.Spectral.Spatial
