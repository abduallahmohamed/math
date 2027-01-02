import Ring.ClockRegular
import Ring.MassLaw
import Ring.BaselineChart
noncomputable section
open Dust.Finite Filter Topology
open scoped ContDiff
namespace Dust.RelMotion
set_option maxHeartbeats 1000000

def matterRhs (g : Tensor) (u : Vec) (ρ : ℝ) (i j : Index) : ℝ :=
  -16 * Real.pi * ρ * (lower g u i * lower g u j + g i j / 2)

def scaledMatter (δ R L ε J w : ℝ) (V : XY) (H : Tensor) (i j : Index) : ℝ :=
  matterRhs (perturbed δ H) (fourVelocity δ R L V H)
    (scaledDensity (perturbed δ H) (gammaAt δ R L V H) R ε J w) i j

lemma perturbed_zero (H : Tensor) : perturbed 0 H = flat := by
  ext i j
  simp [perturbed]

theorem matter_zero {R : ℝ} (hr : 0 < R) (L ε J w : ℝ) (V : XY) (H : Tensor) (i j : Index) :
    scaledMatter 0 R L ε J w V H i j =
      matterRhs flat (basis 0) (w / (2 * R * ε^2 * J)) i j := by
  obtain ⟨_,hg,_,hu⟩ := clock_initial hr L V H
  rw [scaledMatter,perturbed_zero,hg,hu,scaled_flat]

theorem matter_zero_time {R : ℝ} (hr : 0 < R) (L ε J w : ℝ) (V : XY) (H : Tensor) :
    scaledMatter 0 R L ε J w V H 0 0 =
      -8 * Real.pi * (w / (2 * R * ε^2 * J)) := by
  rw [matter_zero hr]
  have h : lower flat (basis 0) 0 = -1 := by
    simp [lower,flat,basis,Matrix.diagonal_apply]
  rw [matterRhs,h,show flat 0 0 = -1 by simp [flat]]
  ring

theorem matter_exact (δ R L ε J w : ℝ) (V : XY) (H : Tensor) (i j : Index) :
    δ^2 * scaledMatter δ R L ε J w V H i j =
      matterRhs (perturbed δ H) (fourVelocity δ R L V H)
        (restDensity δ (perturbed δ H) (gammaAt δ R L V H) R ε J w) i j := by
  unfold scaledMatter matterRhs restDensity
  ring

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {δ R L ε J w : E → ℝ} {V : E → XY} {H : E → Tensor} {x : E}

theorem matter_smooth (hd : ContDiffAt ℝ ∞ δ x) (hr : ContDiffAt ℝ ∞ R x)
    (hl : ContDiffAt ℝ ∞ L x) (he : ContDiffAt ℝ ∞ ε x)
    (hj : ContDiffAt ℝ ∞ J x) (hw : ContDiffAt ℝ ∞ w x) (hv : ContDiffAt ℝ ∞ V x)
    (hh : ∀ i j, ContDiffAt ℝ ∞ (fun p => H p i j) x)
    (hc : ClockRegion (δ x) (R x) (V x) (H x))
    (hm : MassRegular (perturbed (δ x) (H x)) (gammaAt (δ x) (R x) (L x) (V x) (H x))
      (R x) (ε x) (J x)) (i j : Index) :
    ContDiffAt ℝ ∞ (fun p => scaledMatter (δ p) (R p) (L p) (ε p) (J p) (w p) (V p) (H p) i j) x := by
  obtain ⟨hg,_,hu⟩ := clock_regular hd hr hl hv hh hc
  have ht := perturbed_smooth hd hh
  have hρ := scaled_smooth ht hg hr he hj hw hm
  have hb (a : Index) : ContDiffAt ℝ ∞ (fun p => lower (perturbed (δ p) (H p))
      (fourVelocity (δ p) (R p) (L p) (V p) (H p)) a) x := by
    unfold lower
    apply ContDiffAt.sum
    exact fun b _ => (ht a b).mul (hu b)
  exact (contDiffAt_const.mul hρ).mul (((hb i).mul (hb j)).add ((ht i j).div_const 2))
end Dust.RelMotion
