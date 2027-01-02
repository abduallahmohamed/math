import Ring.TubeMatter

noncomputable section
open Dust.Finite MeasureTheory Filter Topology
open scoped ContDiff
namespace Dust.Spectral.Spatial

variable {s t : ℝ}

private theorem motion_lower_value (ht : 3/2 < t) (h : t ≤ s)
    (a : Coeff) (p : Domain) :
    sobolevEmbed ht (lower h a) p = sobolevEmbed (ht.trans_le h) a p := by
  obtain ⟨f,hf,he⟩ := sobolevEmbed_represents (ht.trans_le h) a
  have ha := sobolevEmbed_ae ht _ f ((lower_spec h a).trans hf)
  exact congrFun (Measure.eq_of_ae_eq (ha.symm.trans he)
    (sobolevEmbed ht _).continuous (sobolevEmbed _ a).continuous) p

/-- Forget regularity while preserving the real displacement field. -/
def lowerMotion (hs : 3/2 < s-1) (ht : 3/2 < t-1) (h : t ≤ s) :
    Motion hs →L[ℝ] Motion ht :=
  let A : Vec →L[ℝ] Vec := ContinuousLinearMap.pi fun i => (lower h).comp (.proj i)
  (A.comp (Motion hs).subtypeL).codRestrict (Motion ht) (by
    intro v i p
    change (sobolevEmbed (show 3/2 < t by linarith) (lower h (v.val i)) p).im = 0
    rw [motion_lower_value]
    exact v.property i p)

theorem lowerMotion_apply (hs : 3/2 < s-1) (ht : 3/2 < t-1) (h : t ≤ s)
    (v : Motion hs) (p : Space) :
    (canonicalChart ht).u (lowerMotion hs ht h v) p = (canonicalChart hs).u v p := by
  funext i
  change scalar (show 3/2 < t by linarith) (lower h (v.val i)) p =
    scalar (show 3/2 < s by linarith) (v.val i) p
  rw [scalar,scalar,motion_lower_value]

variable {hs : 3/2 < s-1} {r ε : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {u : E → Motion hs} {W : E → XY → XY}

theorem LocalMotion.lower (hu : LocalMotion hs r x u) (ht : 3/2 < t-1) (h : t ≤ s) :
    LocalMotion ht r x (fun y => lowerMotion hs ht h (u y)) := by
  refine ⟨(lowerMotion hs ht h).contDiff.contDiffAt.comp x hu.1,
    by simp only [hu.2.1,map_zero],?_⟩
  filter_upwards [hu.2.2] with y hy
  intro p hp
  rw [lowerMotion_apply]
  exact hy p hp

omit [NormedSpace ℝ E] in
theorem TubeLabels.lower (hw : TubeLabels hs x u ε W) (ht : 3/2 < t-1) (h : t ≤ s) :
    TubeLabels ht x (fun y => lowerMotion hs ht h (u y)) ε W := by
  filter_upwards [hw] with y hy
  refine ⟨hy.1,hy.2.1,fun p => ?_⟩
  rw [movedPoint,lowerMotion_apply]
  exact hy.2.2 p

end Dust.Spectral.Spatial
