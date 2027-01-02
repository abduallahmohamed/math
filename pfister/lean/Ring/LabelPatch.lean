import Ring.TubeInputs
import Ring.Cutoff
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 280000

open Filter Topology
variable {s : ℝ}

variable {r : ℝ} {hs : 3/2 < s} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E}

open Dust.Finite Dust.Clock
variable {ε : ℝ} {Y : XY → XY}

def LabelPatch (hs : 3/2 < s) (r : ℝ) (x : E) (ε : ℝ) (Y : XY → XY)
    (f : E → XY → ℝ) : Prop :=
  ∃ A : E → Space → ℝ, LocalPatch hs 0 r x A ∧ ∀ᶠ y in 𝓝 x, ∀ p,
    rad (tubeLabel ε Y p) ≤ 2 → A y p = f y (tubeLabel ε Y p)

variable {f g : E → XY → ℝ}

theorem LabelPatch.mul (hf : LabelPatch hs r x ε Y f) (hg : LabelPatch hs r x ε Y g) :
    LabelPatch hs r x ε Y (f*g) := by
  obtain ⟨A,ha,hA⟩ := hf
  obtain ⟨B,hb,hB⟩ := hg
  refine ⟨A*B,ha.mul hb,?_⟩
  filter_upwards [hA,hB] with y h k
  intro p hp
  simp [h p hp,k p hp]

theorem LabelPatch.add (hf : LabelPatch hs r x ε Y f) (hg : LabelPatch hs r x ε Y g) :
    LabelPatch hs r x ε Y (f+g) := by
  obtain ⟨A,ha,hA⟩ := hf
  obtain ⟨B,hb,hB⟩ := hg
  refine ⟨A+B,ha.add hb,?_⟩
  filter_upwards [hA,hB] with y h k
  intro p hp
  simp [h p hp,k p hp]
theorem LabelPatch.sub (hf : LabelPatch hs r x ε Y f) (hg : LabelPatch hs r x ε Y g) :
    LabelPatch hs r x ε Y (f-g) := by
  obtain ⟨A,ha,hA⟩ := hf
  obtain ⟨B,hb,hB⟩ := hg
  refine ⟨A-B,ha.sub hb,?_⟩
  filter_upwards [hA,hB] with y h k
  intro p hp
  simp [h p hp,k p hp]

theorem label_fixed (hs : 3/2 < s) (hr : 4 ≤ r) (he : ε ∈ Set.Ioc (0:ℝ) (1/24))
    (hy : BaselineChart Y) (x : E) {F : XY → ℝ} (hf : ContDiff ℝ ∞ F) :
    LabelPatch hs r x ε Y (fun _ => F) := by
  let G := fun a => diskCutoff a * F a
  have hz (a : XY) (ha : 3 < rad a) : G a = 0 := by
    have h : 9 ≤ a.1^2+a.2^2 := by
      by_contra! hh
      exact ha.not_ge (Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩)
    simp [G,diskCutoff_zero h]
  refine ⟨_,tube_profile_patch hs hr he hy x (diskCutoff_smooth.mul hf) hz,?_⟩
  filter_upwards with y
  intro p hp
  have h := (Real.sqrt_le_iff.mp hp).2
  rw [diskCutoff_one (by linarith : (tubeLabel ε Y p).1^2 + (tubeLabel ε Y p).2^2 ≤ 4),one_mul]

end Dust.Spectral.Spatial
