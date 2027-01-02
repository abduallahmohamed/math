import Ring.SpatialSupport
import Ring.ClockMultiplier
noncomputable section
open Dust.Finite Dust.Clock Real Set
namespace Dust.Spectral

def lapRate (δ ε s : ℝ) := δ * √(speedSq (√s,0)) / ε

lemma lap_rate (δ ε : ℝ) (a : Disk) :
    lapRate δ ε (radiusSq a) = δ * √(speedSq (a 0,a 1)) / ε := by
  have hr : √(radiusSq a) = rad (a 0,a 1) := rfl
  unfold lapRate speedSq
  rw [hr]
  have h : rad (rad (a 0,a 1),0) = rad (a 0,a 1) := by simp [rad]
  rw [h]

theorem dust_tube {ε δ : ℝ} (he : ε ∈ Ioc (0:ℝ) (1/24)) (hd : 0 < δ)
    {W : XY → XY} (hw : BaselineChart W) {ρ : Space → ℝ}
    (hm : SpatialMatter ε (deform W) ρ) :
    ∃ T : Tube, T.X = scaledSection ε (deform W) ∧ T.rate = lapRate δ ε ∧
      (∀ x, 0 < ρ x ↔ ∃ a θ, radiusSq a < 1 ∧ T.point a θ = x) ∧
      (∀ f : Dust.Fields, f.rho = ρ → ∀ x, x ∈ f.support ↔
        ∃ a θ, radiusSq a ≤ 1 ∧ T.point a θ = x) := by
  have hr (s : ℝ) (_ : s ∈ Icc (0:ℝ) 1) : 0 < lapRate δ ε s :=
    div_pos (mul_pos hd (sqrt_pos.mpr (clock_positive _))) he.1
  obtain ⟨T,ht,hv⟩ := spatial_tube he hw hr
  refine ⟨T,ht,hv,matter_interior hm ht,?_⟩
  intro f hf
  exact matter_closed (f:=f) (by rw [hf]; exact hm) ht
end Dust.Spectral
