import Ring.CoordinateBranch
noncomputable section
open Dust.Finite Dust.Clock Dust.Spectral Filter Topology Set
open scoped ContDiff
namespace Dust.RelMotion
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
set_option maxHeartbeats 1500000

def trialRadius (ε : ℝ) (X : E × XY → XY) (p : E × XY) := 1 + ε * (X p).1

def trialJac (X : E × XY → XY) (p : E × XY) :=
  (fderiv ℝ (fun a => X (p.1,a)) p.2).det

lemma trial_jac_smooth {X : E × XY → XY} (hx : ContDiff ℝ ∞ X) :
    ContDiff ℝ ∞ (trialJac X) := by
  let L := ContinuousLinearMap.inr ℝ E XY
  have hd (p : E × XY) : fderiv ℝ (fun a => X (p.1,a)) p.2 = (fderiv ℝ X p).comp L := by
    have hl : HasFDerivAt (fun a => (p.1,a)) L p.2 :=
      (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
    exact ((hx.differentiable (by simp) p).hasFDerivAt.comp p.2 hl).fderiv
  have hc (v : XY) : ContDiff ℝ ∞ (fun p => fderiv ℝ X p (L v)) :=
    (hx.fderiv_right (by simp)).clm_apply contDiff_const
  unfold trialJac
  simp only [hd,det_xy,ContinuousLinearMap.comp_apply]
  exact ((hc _).fst.mul (hc _).snd).sub ((hc _).fst.mul (hc _).snd)

theorem trial_region {ε t : ℝ} (he : 0 < ε) {W : XY → XY}
    (hw : BaselineChart W) (hn : NewtonSmooth ε t W)
    {δ : E → ℝ} {X V : E × XY → XY} {H : E × XY → Tensor}
    (hd : ContDiff ℝ ∞ δ) (hx : ContDiff ℝ ∞ X) (hv : ContDiff ℝ ∞ V)
    (hh : ∀ i j, ContDiff ℝ ∞ (fun p => H p i j))
    (hz : δ 0 = 0) (h0 : ∀ a, X (0,a) = deform W a) :
    ∀ᶠ z in 𝓝 (0:E), ∀ a ∈ closedRegion 2,
      MatterRegion (δ z) (trialRadius ε X (z,a)) ε (trialJac X (z,a)) (V (z,a)) (H (z,a)) := by
  apply matter_tube (δ:=δ ∘ Prod.fst) (R:=trialRadius ε X) (J:=trialJac X)
    (V:=V) (H:=H) he 0
  intro a ha
  have hr : ContDiff ℝ ∞ (trialRadius ε X) := contDiff_const.add (contDiff_const.mul hx.fst)
  refine ⟨(hd.comp contDiff_fst).contDiffAt,hr.contDiffAt,(trial_jac_smooth hx).contDiffAt,
    hv.contDiffAt,fun i j => (hh i j).contDiffAt,hz,?_,?_⟩
  · change 0 < 1 + ε * (X (0,a)).1
    rw [h0]
    exact lt_of_lt_of_le (by norm_num) (hn.2.2.2.2.2.2.2 a ha)
  · change 0 < (fderiv ℝ (fun b => X (0,b)) a).det
    rw [funext h0]
    exact hw.small.toSmallChange.positive a
end Dust.RelMotion
