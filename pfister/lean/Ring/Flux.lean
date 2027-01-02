import Ring.Cofactor
import Ring.Piola
import Ring.LabelIntegrable

noncomputable section
open MeasureTheory Set
namespace Dust.Finite

variable {u : XY → XY} {s : Set XY} {k : NNReal} {F G ψ : XY → ℝ}

def defectX (u : XY → XY) (p : XY) := (1,0) - cofX u p
def defectZ (u : XY → XY) (p : XY) := (0,1) - cofZ u p

def fluxTest (v w : XY → XY) (f g ψ : XY → ℝ) (p : XY) :=
  f p * fderiv ℝ ψ p (v p) + g p * fderiv ℝ ψ p (w p)

def correction (u : XY → XY) (F G ψ : XY → ℝ) :=
  ∫ p, fluxTest (defectX u) (defectZ u) (localized u F) (localized u G) ψ p

lemma SmallChange.cof_cont (h : SmallChange u k) : Continuous (cofX u) ∧ Continuous (cofZ u) := by
  have hc := h.smooth.continuous_fderiv (by simp)
  unfold cofX cofZ
  constructor <;> fun_prop

theorem SmallChange.cut_flux (h : SmallChange u k) (F G ψ : XY → ℝ) :
    cutPair u F G ψ =
      ∫ p, fluxTest (cofX u) (cofZ u) (localized u F) (localized u G) ψ p := by
  apply integral_congr_ae
  filter_upwards with p
  simp only [fluxTest,localized,Pi.mul_apply,Function.comp_apply,h.left p,
    ← h.cof_x p,← h.cof_z p,map_smul,smul_eq_mul,abs_of_pos (h.positive p)]
  ring

theorem LocalChart.flux_integrable (h : LocalChart u k s)
    (hf : IntegrableOn F (closedRegion 4)) (hg : IntegrableOn G (closedRegion 4))
    (hψ : ContDiff ℝ 1 ψ) {v w : XY → XY} (hv : Continuous v) (hw : Continuous w) :
    Integrable (fluxTest v w (localized u F) (localized u G) ψ) := by
  have hc := hψ.continuous_fderiv (by simp)
  exact (h.localized_integrable hf _ (hc.clm_apply hv)).add
    (h.localized_integrable hg _ (hc.clm_apply hw))

theorem LocalChart.split_flux (h : LocalChart u k s)
    (hf : IntegrableOn F (closedRegion 4)) (hg : IntegrableOn G (closedRegion 4))
    (hψ : ContDiff ℝ 1 ψ) :
    (∫ p, gradientPair (localized u F) (localized u G) ψ p) =
      correction u F G ψ + cutPair u F G ψ := by
  obtain ⟨hx,hz⟩ := h.cof_cont
  unfold correction
  rw [h.cut_flux, ← integral_add (h.flux_integrable (v := defectX u) (w := defectZ u) hf hg hψ
    ((continuous_const (y := ((1,0) : XY))).sub hx) ((continuous_const (y := ((0,1) : XY))).sub hz)) (h.flux_integrable hf hg hψ hx hz)]
  apply integral_congr_ae
  filter_upwards with p
  simp only [gradientPair,fluxTest,defectX,defectZ,map_sub]
  ring

theorem SmallChange.defect_bound (h : SmallChange u k) (p : XY) :
    ‖defectX u p‖ ≤ (k : ℝ) ∧ ‖defectZ u p‖ ≤ (k : ℝ) := by
  have hb (v : XY) (hv : ‖v‖ = 1) : ‖fderiv ℝ u p v‖ ≤ (k : ℝ) := by
    simpa only [hv,mul_one] using ((fderiv ℝ u p).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (h.bound p) (norm_nonneg v))
  have hx := hb (1,0) (by simp [Prod.norm_def])
  have hz := hb (0,1) (by simp [Prod.norm_def])
  simp only [defectX,defectZ,cofX,cofZ,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,
    max_le_iff,sub_add_cancel_left,zero_sub,neg_neg,norm_neg] at *
  exact ⟨⟨hz.2,hx.2⟩,⟨hz.1,hx.1⟩⟩
end Dust.Finite
