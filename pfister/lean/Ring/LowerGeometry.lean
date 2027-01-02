import Ring.CompareField
import Ring.LowerMotion
noncomputable section
open Dust.Finite Dust.Clock MeasureTheory Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 430000
variable {s ε : ℝ} {Y : XY → XY}

variable {r t : ℝ} {hs : 3/2 < s-1} {ht : 3/2 < t-1}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {u : E → Motion hs} {W : E → XY → XY} {δ τ : E → ℝ}
  {a : SourceArray hs r}

theorem thirdOrder : 3/2 < (3:ℝ)-1 := by norm_num
theorem fourthOrder : 3/2 < (4:ℝ)-1 := by norm_num

theorem lower_geometry (he : ε ∈ Ioc (0:ℝ) (1/24)) (hw : BaselineChart (W x))
    (hg : LabelGeometry fourthOrder 8 x ε W) :
    LabelGeometry thirdOrder 8 x ε W := by
  have transfer {f : E → XY → ℝ} (h : LabelPatch fourthOrder 8 x ε (W x) f) :
      LabelPatch thirdOrder 8 x ε (W x) f := by
    have ht := h.disk (by norm_num) ⟨3,by norm_num⟩ he hw
    have hv := (ht.lower (by norm_num)).patch (r := 8) (by norm_num) (by norm_num) ⟨2,by norm_num⟩ he hw
    have aux {k : ℝ} (e : k = 3-1) {hk : 3/2 < k} (q : LabelPatch hk 8 x ε (W x) f) :
        LabelPatch thirdOrder 8 x ε (W x) f := by subst k; exact q
    exact aux (k := (4:ℝ)-1-1) (by norm_num) hv
  exact ⟨transfer hg.radius,transfer hg.area,transfer hg.v₁,transfer hg.v₂⟩

end Dust.Spectral.Spatial
