import Ring.VelocityCollar
noncomputable section
open Dust.Finite Dust.Clock Dust.RelMotion Real Set Filter Topology
open scoped ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 1800000
variable {δ ε t : ℝ} {W V : XY → XY} {H : XY → Tensor} {f : Dust.Fields}

def extendVelocity (ε : ℝ) (W : XY → XY) (v : XY → Vec) (x : Space) : Vec :=
  let c := fun i => cutLabel ε W (fun a => v a i / radiusAt ε W a) x
  ![cutLabel ε W (fun a => v a 0) x, x 0 * c 1 - x 1 * c 2,
    x 1 * c 1 + x 0 * c 2, cutLabel ε W (fun a => v a 3) x]

theorem extendVelocity_spin (ε : ℝ) (W : XY → XY) (v : XY → Vec) (θ : ℝ) (x : Space) :
    extendVelocity ε W v (spin θ x) = liftSpin θ (extendVelocity ε W v x) := by
  have h (g : XY → ℝ) : cutLabel ε W g (spin θ x) = cutLabel ε W g x := by
    simp only [cutLabel,sectionAt_spin]
  unfold extendVelocity
  simp only [h]
  ext i
  fin_cases i <;> simp [liftSpin,spin,spacePart,rotation,xy] <;> ring

theorem extendVelocity_base (he : ε ∈ Ioc (0:ℝ) (1/24)) (hw : BaselineChart W)
    (v : XY → Vec) {a : XY} (ha : rad a ≤ 1) :
    extendVelocity ε W v (atMeridian ε W a) = v a := by
  have hr := meridian_positive hw he (show rad a ≤ 3 by linarith)
  unfold extendVelocity
  simp only [cutLabel_meridian he hw _ ha]
  ext i
  fin_cases i <;> simp [atMeridian,radiusAt,mul_div_cancel₀ _ hr.ne']

theorem extendVelocity_smooth (he : ε ∈ Ioc (0:ℝ) (1/24)) (hw : BaselineChart W)
    {v : XY → Vec} (hv : ∀ a ∈ closedRegion 2, ∀ i, ContDiffAt ℝ ∞ (fun p => v p i) a)
    (i : Index) : ContDiff ℝ ∞ (fun x => extendVelocity ε W v x i) := by
  have hx : ContDiff ℝ ∞ (deform W) := contDiff_id.add hw.smooth
  have hr : ContDiff ℝ ∞ (radiusAt ε W) := contDiff_const.add (contDiff_const.mul hx.fst)
  have hp (a : XY) (ha : a ∈ closedRegion 2) : 0 < radiusAt ε W a := by
    apply meridian_positive hw he
    apply sqrt_le_iff.mpr
    change a.1^2+a.2^2 ≤ 2^2 at ha
    exact ⟨by norm_num,by linarith⟩
  have hc (j : Index) := cutLabel_smooth he hw (v:=fun p => v p j / radiusAt ε W p)
    (fun a ha => (hv a ha j).fun_div hr.contDiffAt (hp a ha).ne')
  have ht (j : Index) := cutLabel_smooth he hw (v:=fun p => v p j) (fun a ha => hv a ha j)
  have h0 : ContDiff ℝ ∞ (fun x : Space => x 0) := by fun_prop
  have h1 : ContDiff ℝ ∞ (fun x : Space => x 1) := by fun_prop
  fin_cases i
  · exact ht 0
  · exact (h0.mul (hc 1)).sub (h1.mul (hc 2))
  · exact (h1.mul (hc 1)).add (h0.mul (hc 2))
  · exact ht 3
end Dust.Spectral
