import Ring.ClockRoot
import Ring.ClockTensor
noncomputable section
namespace Dust.RelMotion
open Dust.Finite
set_option maxHeartbeats 700000

def gammaAt (δ R L : ℝ) (V : XY) (H : Tensor) :=
  clockFactor δ L (coeffA δ V H) (coeffC δ R H) (coeffD δ R V H)

def rateAt (δ R L : ℝ) (V : XY) (H : Tensor) :=
  angularRate δ L (coeffA δ V H) (coeffC δ R H) (coeffD δ R V H)

def fourVelocity (δ R L : ℝ) (V : XY) (H : Tensor) : Vec :=
  gammaAt δ R L V H • velocity δ R (rateAt δ R L V H) V

def ClockRegion (δ R : ℝ) (V : XY) (H : Tensor) :=
  coeffA δ V H < 0 ∧ 0 < coeffC δ R H

variable {δ R : ℝ} {V : XY} {H : Tensor}

theorem clock_physical (hc : ClockRegion δ R V H) (hs : ∀ i j, H i j = H j i) (Z L : ℝ) :
    let u := fourVelocity δ R L V H
    u 0 = gammaAt δ R L V H ∧ 0 < u 0 ∧ pairing (perturbed δ H) u u = -1 ∧
      pairing (perturbed δ H) u (axial ![R,0,Z]) = δ * L := by
  intro u
  have ht := clock_solution hc.1 hc.2 δ L (coeffD δ R V H)
  have he : u 0 = gammaAt δ R L V H := by simp [u,fourVelocity,velocity]
  refine ⟨he,he.symm ▸ ht.1,?_,?_⟩
  · exact (clock_norm δ R _ _ V H hs).trans ht.2.1
  · rw [← phiVec_axial]
    exact (clock_axial δ R _ _ V H).trans (congrArg (δ * ·) ht.2.2)

theorem clock_physical_unique (hc : ClockRegion δ R V H) (hs : ∀ i j, H i j = H j i)
    (hd : δ ≠ 0) (Z L γ b : ℝ) (hp : 0 < γ)
    (hn : pairing (perturbed δ H) (γ • velocity δ R b V) (γ • velocity δ R b V) = -1)
    (hm : pairing (perturbed δ H) (γ • velocity δ R b V) (axial ![R,0,Z]) = δ * L) :
    γ = gammaAt δ R L V H ∧ b = rateAt δ R L V H := by
  rw [clock_norm _ _ _ _ _ _ hs] at hn
  rw [← phiVec_axial,clock_axial] at hm
  exact ClockLaw.unique ⟨hp,hn,mul_left_cancel₀ hd hm⟩ hc.1 hc.2

theorem clock_initial (hr : 0 < R) (L : ℝ) (V : XY) (H : Tensor) :
    ClockRegion 0 R V H ∧ gammaAt 0 R L V H = 1 ∧ rateAt 0 R L V H = L/R^2 ∧
    fourVelocity 0 R L V H = basis 0 := by
  have hh := clock_flat L (sq_pos_of_pos hr)
  have hg : gammaAt 0 R L V H = 1 := by simpa only [gammaAt,coeffA_zero,coeffC_zero,coeffD_zero] using hh.1
  refine ⟨by simp [ClockRegion,sq_pos_of_pos hr],hg,?_,?_⟩
  · simpa only [rateAt,coeffA_zero,coeffC_zero,coeffD_zero] using hh.2
  · rw [fourVelocity,hg,one_smul]
    ext i
    fin_cases i <;> simp [velocity,basis]
end Dust.RelMotion
