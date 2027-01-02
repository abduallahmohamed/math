import Ring.RecoverNear
import Ring.RecoverDisk
open Set Dust.Finite MeasureTheory Filter Topology
noncomputable section
namespace Dust.Spectral
set_option maxHeartbeats 1200000
variable {r : ℝ} {n : ℕ} {U V : XY → Scalar}
def shapeInput (hr : 1 < r-1) (e : ℝ) (x : ForceParam) : Shape :=
  (e,trimOp (show 1 < r by linarith) x.1)

def responseData (hr : 1 < r-1) (hn : r-1 ≤ 2*n) (e : ℝ)
    (h : GoodProfile U) (j : GoodProfile V) (F G : ForceParam → Coeff)
    (x : ForceParam) : ResponseInputs :=
  ((shapeInput hr e x,x.2,(diskBand hr hn h x,diskBand hr hn j x)),(F x,G x))

lemma response_c1 (hr : 1 < r-1) (hn : r-1 ≤ 2*n) (e : ℝ)
    (h : GoodProfile U) (j : GoodProfile V) {F G : ForceParam → Coeff}
    {x : ForceParam} (hp : (diskLabels hr x).1 ∈ positions Labels)
    (hf : ContDiffAt ℝ 1 F x) (hg : ContDiffAt ℝ 1 G x) :
    ContDiffAt ℝ 1 (responseData hr hn e h j F G) x := by
  have hs : ContDiff ℝ 1 (shapeInput hr e) := by unfold shapeInput; fun_prop
  exact (hs.contDiffAt.prodMk (contDiffAt_snd.prodMk
    (((diskBand_smooth hr hn h hp).of_le (by simp)).prodMk
      ((diskBand_smooth hr hn j hp).of_le (by simp))))).prodMk (hf.prodMk hg)

def responseRing (hr : 1 < r-1) (hn : r-1 ≤ 2*n) (A : ℝ) {e : ℝ}
    (he : e ∈ Ioc (0:ℝ) (1/24)) :=
  responseData hr hn e (radialGood 1 0 he) (radialGood 0 1 he)
    (weakRing hr A 1 0 e) (weakRing hr A 0 1 e)

def responseFlat (hr : 1 < r-1) (hn : r-1 ≤ 2*n) (A : ℝ) :=
  responseData hr hn 0 (flatGood 1 0) (flatGood 0 1)
    (weakFlat hr A 1 0) (weakFlat hr A 0 1)

lemma response_both (hr : 1 < r-1) (hn : r-1 ≤ 2*n) (A : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ he : e ∈ Ioc (0:ℝ) (1/24),
      ∀ x : ForceParam, ‖x.1‖ < η → ‖x.2‖ < A →
      ContDiffAt ℝ 1 (responseRing hr hn A he) x ∧
      ContDiffAt ℝ 1 (responseFlat hr hn A) x := by
  obtain ⟨η,hη,hp⟩ := disk_inside hr
  obtain ⟨ρ,hρ,hw⟩ := weakDomain_inside hr A
  have hx := weak_c1 hr A (by norm_num : (1:ℝ)^2+0^2 ≤ 1)
  have hy := weak_c1 hr A (by norm_num : (0:ℝ)^2+1^2 ≤ 1)
  refine ⟨min η ρ,lt_min hη hρ,?_⟩
  filter_upwards [hx.1,hy.1] with e h₁ h₂
  intro he x hs ha
  have h := hp x (lt_min_iff.mp hs).1
  have hd : weakDomain hr A ∈ 𝓝 x := isOpen_interior.mem_nhds (hw x (lt_min_iff.mp hs).2 ha)
  exact ⟨response_c1 hr hn e _ _ h (h₁.contDiffAt hd) (h₂.contDiffAt hd),
    response_c1 hr hn 0 _ _ h (hx.2.1.contDiffAt hd) (hy.2.1.contDiffAt hd)⟩
end Dust.Spectral
