import Ring.RealPlane
import Ring.DiskResponse
open Set Dust.Finite Dust.Bootstrap MeasureTheory Filter Topology
noncomputable section
namespace Dust.Spectral
set_option maxHeartbeats 1200000
variable {r : ℝ} {n : ℕ} {U V : XY → Scalar}

def Stable (hr : 1 < r-1) (n : ℕ) (q : Shape) :=
  ‖radiusOp hr q‖ < 1 ∧ ‖(qAction n r).op‖ * ‖shapeOp hr q‖ < 1

lemma solve_c1 (hr : 1 < r-1) (hn : r ≤ 2*n)
    {D : ForceParam → ResponseInputs} {x : ForceParam}
    (hc : ContDiffAt ℝ 1 D x) (hs : Stable hr n (D x).1.1) :
    ContDiffAt ℝ 1 (recover hr hn ∘ D) x :=
  ((recover_smooth hn (D x) hs.1 hs.2).of_le (by simp)).comp x hc

def RealDiskAgrees (h : 1 < r) (z : Pair) (u : XY → XY) (w : XY → ℝ)
    (U V : XY → Scalar) :=
  DiskAgrees h z u w U V ∧ z.1 ∈ realPlane h ∧ z.2 ∈ realPlane h

lemma solve_disk {hr : 1 < r-1} (hn : r ≤ 2*n) (ht : r-1 ≤ 2*n)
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
    RealDiskAgrees (show 1 < r by linarith)
      (recover hr hn (responseData hr ht e h j F G x)) u w U V := by
  have ha : Represents hr x.2 ((closedRegion (3/2)).indicator w) := by
    rw [Set.indicator_eq_self.mpr hs]; exact hw
  have hv : RealPair (F x,G x) (localSigned u w U) (localSigned u w V) := ⟨hf,hg⟩
  have hz := recover_spec hn (q := shapeInput hr e x)
    (b := (diskBand hr ht h x,diskBand hr ht j x)) (v := (F x,G x))
    hc (measurableSet_closedRegion _) (trim_rep hx) he he' hb.1 ha
    (diskBand_rep ht h hx hw hp) (diskBand_rep ht j hx hw hp) ⟨hf,hg⟩ hl hk hb.2
  exact ⟨recover_disk _ hv hz,realPlane_of_realize _ hv hz⟩

lemma stable_region (hr : 1 < r-1) (n : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ x : ForceParam, ‖x.1‖ < η → ∀ e : ℝ, 0 ≤ e → e < η →
      Stable hr n (shapeInput hr e x) := by
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp (recover_near hr n)
  let L := trimOp (show 1 < r by linarith)
  obtain ⟨ρ,hρ,hL⟩ := Metric.continuousAt_iff.mp (L.continuous.continuousAt (x := 0)) δ hδ
  refine ⟨min δ ρ,lt_min hδ hρ,?_⟩
  intro x hx e he he'
  apply h
  have hh := hL (show dist x.1 0 < ρ by simpa using (lt_min_iff.mp hx).2)
  rw [map_zero,dist_zero_right] at hh
  rw [dist_zero_right,Prod.norm_def]
  exact max_lt ((Real.norm_of_nonneg he).trans_lt (lt_min_iff.mp he').1) hh
end Dust.Spectral
