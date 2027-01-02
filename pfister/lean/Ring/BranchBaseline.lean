import Ring.MatterSupport
import Ring.LimitCompact
import Ring.FieldResidual
import Ring.Inversion
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 280000

open Filter Topology
variable {s : ℝ}

open Dust.Finite
variable {r : ℝ} {hs : 3/2 < s-1} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {u : E → Motion hs} {δ : E → ℝ} {a : SourceArray hs r}
  {ε : ℝ} {t : E → ℝ} {W : E → XY → XY}

theorem baseline_array_at (hs : 3/2 < s-1) (he : ε ∈ Set.Ioc (0:ℝ) (1/24))
    {Y : XY → XY} (hw : BaselineChart Y) {R : ℝ} (hR : 4 ≤ R) :
    ∃ b : SourceArray hs R, branchMetric hs R 0 b = sourceLimit ε Y := by
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  have hc := limit_compact he hw
  have hr : 1 ≤ R := by linarith
  obtain ⟨A,hA⟩ := smooth_coord hs (Complex.ofRealCLM.contDiff.comp
    ((limit_smooth he hw).comp L.contDiff)) ((hc.comp_homeomorph L.toHomeomorph).comp_left rfl)
  have hp : LocalPatch hs 4 R (0:ℝ) (fun _ => limitDensity ε Y) := by
    apply compact_patch (A := fun _ => A) hr contDiffAt_const
    filter_upwards with y
    refine ⟨hA,?_⟩
    intro p h
    by_contra hn
    exact (fixedBox_radial_lt (limit_support_box he hw hn)).not_ge (hR.trans h)
  have hu : LocalMotion hs R (0:ℝ) (fun _ => 0) := by
    refine ⟨contDiffAt_const,rfl,?_⟩
    filter_upwards with y
    simp
  have hf (i j : Index) : LocalPatch hs 4 R (0:ℝ)
      (fun _ p => sourceLimit ε Y (movedPoint (canonicalChart hs) 0 p) i j) := by
    apply (hp.scale (contDiffAt_const (c := if i = j then -8 * Real.pi else 0))).congr
    filter_upwards with y
    funext p
    by_cases hij : i = j <;> simp [sourceLimit,hij,movedPoint]
  obtain ⟨B,_,hb,_⟩ := branch_lift (F := fun _ => sourceLimit ε Y) hr hu hf
  exact ⟨B 0,hb.self_of_nhds⟩

theorem baseline_array (hs : 3/2 < s-1) (he : ε ∈ Set.Ioc (0:ℝ) (1/24))
    {Y : XY → XY} (hw : BaselineChart Y) :
    ∀ᶠ R in atTop, ∃ b : SourceArray hs R, branchMetric hs R 0 b = sourceLimit ε Y := by
  filter_upwards [eventually_ge_atTop 4] with R hr
  exact baseline_array_at hs he hw hr

end Dust.Spectral.Spatial
