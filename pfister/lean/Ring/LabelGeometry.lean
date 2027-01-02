import Ring.LabelPatch

noncomputable section
open Dust.Finite Dust.Clock
open scoped ContDiff
namespace Dust.Spectral.Spatial
variable {s r ε : ℝ} {hs : 3/2 < s} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {W : E → XY → XY}

structure LabelGeometry (hs : 3/2 < s) (r : ℝ) (x : E) (ε : ℝ) (W : E → XY → XY) : Prop where
  radius : LabelPatch hs r x ε (W x) (fun y => radiusAt ε (W y))
  area : LabelPatch hs r x ε (W x) (fun y => areaAt (W y))
  v₁ : LabelPatch hs r x ε (W x) (fun y a => (sectionVelocity (W y) a).1)
  v₂ : LabelPatch hs r x ε (W x) (fun y a => (sectionVelocity (W y) a).2)

theorem label_geometry (hr : 4 ≤ r) (he : ε ∈ Set.Ioc (0:ℝ) (1/24))
    (hy : BaselineChart (W x))
    (hx : LabelPatch hs r x ε (W x) (fun y a => (deform (W y) a).1))
    (h11 : LabelPatch hs r x ε (W x) (fun y a => (fderiv ℝ (deform (W y)) a (1,0)).1))
    (h12 : LabelPatch hs r x ε (W x) (fun y a => (fderiv ℝ (deform (W y)) a (0,1)).1))
    (h21 : LabelPatch hs r x ε (W x) (fun y a => (fderiv ℝ (deform (W y)) a (1,0)).2))
    (h22 : LabelPatch hs r x ε (W x) (fun y a => (fderiv ℝ (deform (W y)) a (0,1)).2)) :
    LabelGeometry hs r x ε W := by
  have hc (c : ℝ) := label_fixed hs hr he hy x (contDiff_const (c := c))
  have ha := label_fixed hs hr he hy x (contDiff_fst (E := ℝ) (F := ℝ))
  have hb := label_fixed hs hr he hy x (contDiff_snd (E := ℝ) (F := ℝ)).neg
  have hv := label_fixed hs hr he hy x (speed_smooth.sqrt (fun a => (clock_positive a).ne'))
  have ht (L : XY →L[ℝ] XY) (a : XY) :
      L (-a.2,a.1) = -a.2 • L (1,0) + a.1 • L (0,1) := by
    rw [← map_smul,← map_smul,← map_add]
    simp
  refine ⟨(hc 1).add ((hc ε).mul hx),?_,?_,?_⟩
  · change LabelPatch hs r x ε (W x) (fun y a => areaAt (W y) a)
    simp only [areaAt,det_xy]
    exact (h11.mul h22).sub (h12.mul h21)
  · simp only [sectionVelocity,ht]
    exact hv.mul ((hb.mul h11).add (ha.mul h12))
  · simp only [sectionVelocity,ht]
    exact hv.mul ((hb.mul h21).add (ha.mul h22))

end Dust.Spectral.Spatial
