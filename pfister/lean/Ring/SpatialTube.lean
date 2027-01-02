import Ring.RevolveChart
noncomputable section
open Dust.Finite Dust.Clock Set
open scoped ContDiff
namespace Dust.Spectral

def scaledSection (ε : ℝ) (F : XY → XY) (a : Disk) : Disk :=
  ![1 + ε * (F (a 0,a 1)).1, ε * (F (a 0,a 1)).2]

theorem spatial_tube {ε : ℝ} (he : ε ∈ Ioc (0:ℝ) (1/24)) {W : XY → XY}
    (hw : BaselineChart W) {rate : ℝ → ℝ} (hr : ∀ r ∈ Icc (0:ℝ) 1, 0 < rate r) :
    ∃ T : Tube, T.X = scaledSection ε (deform W) ∧ T.rate = rate := by
  let X := scaledSection ε (deform W)
  let G := fun y : Disk => undo W ((y 0 - 1)/ε, y 1/ε)
  let Y := fun y : Disk => (![ (G y).1, (G y).2 ] : Disk)
  have hx : ContDiff ℝ ∞ X := by
    have hf : ContDiff ℝ ∞ (deform W) := contDiff_id.add hw.smooth
    rw [contDiff_pi]
    intro i
    fin_cases i <;> simp [X,scaledSection] <;> fun_prop
  have hy : ContDiff ℝ ∞ Y := by
    have hi := hw.inverse
    have hg : ContDiff ℝ ∞ G := by unfold G; fun_prop
    rw [contDiff_pi]
    intro i
    fin_cases i <;> simp [Y] <;> fun_prop
  have hl : Function.LeftInverse Y X := by
    intro a
    have h : G (X a) = (a 0,a 1) := by
      simp [G,X,scaledSection,he.1.ne',hw.small.left (a 0,a 1)]
    ext i
    fin_cases i <;> simp [Y,h]
  refine ⟨⟨X,rate,hx,hl.injective.injOn,?_,?_,?_⟩,rfl,rfl⟩
  · intro a _ u v huv
    have hf : (fderiv ℝ Y (X a)).comp (fderiv ℝ X a) = ContinuousLinearMap.id ℝ Disk := by
      rw [← fderiv_comp a (hy.differentiable (by simp) _) (hx.differentiable (by simp) _),
        hl.id,fderiv_id]
    exact (show Function.LeftInverse (fderiv ℝ Y (X a)) (fderiv ℝ X a) from
      fun w => DFunLike.congr_fun hf w).injective huv
  · intro a ha
    have hp : rad (a 0,a 1) ≤ 3 := by
      unfold radiusSq at ha
      exact Real.sqrt_le_iff.mpr ⟨by norm_num,by dsimp; linarith⟩
    have ho : ∀ p, 3 < rad p → deform W p = p := by
      intro p hh
      simp [deform,hw.outside p hh]
    exact scaled_positive he (inside_of_fixed hw.small.left.injective ho hp)
  · intro a ha
    exact hr _ ⟨by unfold radiusSq; positivity,ha⟩
end Dust.Spectral
