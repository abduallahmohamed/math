import Ring.DivLocal
import Ring.DivSmooth
open Set Dust.Finite Dust.Bootstrap MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
namespace Dust.Spectral
set_option maxHeartbeats 1500000
variable {r : ℝ} {n : ℕ} {U V : XY → Scalar}

def divDisk (hr : 1 < r-1) (ht : r-1 ≤ 2*n) (B : Op) (e : ℝ)
    (h : GoodProfile U) (j : GoodProfile V) (x : ForceParam) :=
  divSolve hr B (shapeInput hr e x,x.2,(diskBand hr ht h x,diskBand hr ht j x))

lemma div_disk_smooth (hr : 1 < r-1) (ht : r-1 ≤ 2*n) (B : Op) (e : ℝ)
    (h : GoodProfile U) (j : GoodProfile V) {x : ForceParam}
    (hp : (diskLabels hr x).1 ∈ positions Labels)
    (hz : ‖radiusOp hr (shapeInput hr e x)‖ < 1)
    (ha : ‖B‖ * ‖shapeOp hr (shapeInput hr e x)‖ < 1) :
    ContDiffAt ℝ ∞ (divDisk hr ht B e h j) x := by
  have hs : ContDiff ℝ ∞ (shapeInput hr e) := by unfold shapeInput; fun_prop
  have hb := hs.contDiffAt.prodMk (contDiffAt_snd.prodMk
    ((diskBand_smooth hr ht h hp).prodMk (diskBand_smooth hr ht j hp)))
  exact (div_smooth (hr := hr) B (_,x.2,(diskBand hr ht h x,diskBand hr ht j x))
    hz ha).comp x hb

lemma div_region (hr : 1 < r-1) (B : Op) :
    ∃ η : ℝ, 0 < η ∧ ∀ x : ForceParam, ‖x.1‖ < η → ∀ e : ℝ, 0 ≤ e → e < η →
      ‖B‖ * ‖shapeOp hr (shapeInput hr e x)‖ < 1 := by
  have hz : ‖radiusOp hr 0‖ < 1 := by simp [radiusOp,radiusTerm]
  have h₂ : ‖B‖ * ‖shapeOp hr 0‖ < 1 := by simp [shapeOp_zero]
  have hn : ∀ᶠ q : Shape in 𝓝 0, ‖B‖ * ‖shapeOp hr q‖ < 1 :=
    (continuousAt_const.mul (shapeOp_smooth hz).continuousAt.norm).eventually (gt_mem_nhds h₂)
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp hn
  let L := trimOp (show 1 < r by linarith)
  obtain ⟨ρ,hρ,hL⟩ := Metric.continuousAt_iff.mp (L.continuous.continuousAt (x := 0)) δ hδ
  refine ⟨min δ ρ,lt_min hδ hρ,?_⟩
  intro x hx e he he'
  apply h
  have hh := hL (show dist x.1 0 < ρ by simpa using (lt_min_iff.mp hx).2)
  rw [map_zero,dist_zero_right] at hh
  rw [dist_zero_right,Prod.norm_def]
  exact max_lt ((Real.norm_of_nonneg he).trans_lt (lt_min_iff.mp he').1) hh

lemma div_disk_eq {B : Op} (hB : LocalLeft r B) {hr : 1 < r-1} (hn : r ≤ 2*n) (ht : r-1 ≤ 2*n)
    {e : ℝ} (h : GoodProfile U) (j : GoodProfile V)
    {F G : ForceParam → Coeff} {x : ForceParam} {u : XY → XY} {w : XY → ℝ} {k : NNReal}
    (hc : LocalChart (trim u) k (closedRegion (3/2))) (hx : ShapeRep hr u x.1)
    (hw : Represents hr x.2 w) (hs : Function.support w ⊆ closedRegion (3/2))
    (hp : (diskLabels hr x).1 ∈ positions Labels)
    (he : 0 ≤ e) (he' : e ≤ 1/24) (hb : Stable hr n (shapeInput hr e x))
    (hk : ‖(qAction n 0).op‖ * cost k e < 1)
    (hf : IsRealRep (F x) (localSigned u w U)) (hg : IsRealRep (G x) (localSigned u w V))
    (hl : ∀ ψ, ContDiff ℝ 1 ψ → fluxEquation (trim u) (closedRegion (3/2)) w e
      (signedField (trim u) (closedRegion (3/2)) w U)
      (signedField (trim u) (closedRegion (3/2)) w V) ψ) :
    ‖B‖ * ‖shapeOp hr (shapeInput hr e x)‖ < 1 →
    divDisk hr ht B e h j x = recover hr hn (responseData hr ht e h j F G x) := by
  intro hsmall
  have ha : Represents hr x.2 ((closedRegion (3/2)).indicator w) := by
    rw [Set.indicator_eq_self.mpr hs]; exact hw
  have hv : RealPair (F x,G x) (localSigned u w U) (localSigned u w V) := ⟨hf,hg⟩
  have hz := div_recover hn (q := shapeInput hr e x)
    (b := (diskBand hr ht h x,diskBand hr ht j x)) (v := (F x,G x))
    hc (measurableSet_closedRegion _) (trim_rep hx) he he' hb.1 ha
    (diskBand_rep ht h hx hw hp) (diskBand_rep ht j hx hw hp) ⟨hf,hg⟩ hl hk hb.2
  exact div_solve_eq (hr := hr) B (shapeInput hr e x,x.2,(diskBand hr ht h x,diskBand hr ht j x))
    hsmall _ (hB _ _ (trim u) _ _ hz.2 hv) hz.1
end Dust.Spectral
