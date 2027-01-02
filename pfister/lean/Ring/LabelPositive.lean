import Ring.LabelPatch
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
variable {ε : ℝ} {Y : XY → XY} {f : E → XY → ℝ}

theorem tube_constant (hs : 3/2 < s) (hr : 4 ≤ r) (he : ε ∈ Set.Ioc (0:ℝ) (1/24))
    (hy : BaselineChart Y) (x : E) {F : XY → ℝ} (hf : ContDiff ℝ ∞ F)
    (ho : ∀ a, 3 < rad a → F a = 1) :
    LocalPatch hs 0 r x (fun _ p => F (tubeLabel ε Y p)) := by
  have hh := tube_profile_patch hs hr he hy x (hf.sub (contDiff_const (c := (1:ℝ))))
    (fun a ha => sub_eq_zero.mpr (ho a ha))
  apply (hh.add (localPatch_one hs (by linarith) x)).congr
  filter_upwards with y
  funext p
  simp

theorem LabelPatch.positive_extension (hf : LabelPatch hs r x ε Y f)
    (hr : 4 ≤ r) (he : ε ∈ Set.Ioc (0:ℝ) (1/24)) (hy : BaselineChart Y)
    (h0 : ContDiff ℝ ∞ (f x)) (hp : ∀ a, rad a ≤ 3 → 0 < f x a) :
    ∃ A : E → Space → ℝ, LocalPatch hs 0 r x A ∧ (∀ p, 0 < A x p) ∧
      LocalPatch hs 0 r x (fun _ p => (A x p)⁻¹) ∧
      ∀ᶠ y in 𝓝 x, ∀ p, rad (tubeLabel ε Y p) ≤ 2 → A y p = f y (tubeLabel ε Y p) := by
  let F := fun a => 1 + diskCutoff a * (f x a - 1)
  have hd : ContDiff ℝ ∞ F := contDiff_const.add (diskCutoff_smooth.mul (h0.sub contDiff_const))
  have ho (a : XY) (ha : 3 < rad a) : F a = 1 := by
    have h : 9 ≤ a.1^2+a.2^2 := by
      by_contra! hh
      exact ha.not_ge (Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩)
    simp [F,diskCutoff_zero h]
  have hpos (a) : 0 < F a := by
    by_cases h : 3 < rad a
    · rw [ho a h]; norm_num
    have ht := hp a (le_of_not_gt h)
    obtain ⟨hl,hu⟩ := diskCutoff_bounds a
    unfold F
    rcases hl.eq_or_lt with hz|hz
    · rw [← hz]; norm_num
    nlinarith
  obtain ⟨B,hb,hB⟩ := hf
  have hc : LocalPatch hs 0 r x (fun _ => B x) := by
    obtain ⟨C,_,hC⟩ := hb
    exact ⟨fun _ => C x,contDiffAt_const,Eventually.of_forall fun _ => hC.self_of_nhds⟩
  have hA := (hb.sub hc).add (tube_constant hs hr he hy x hd ho)
  refine ⟨_,hA,?_,?_,?_⟩
  · intro p; simpa using hpos (tubeLabel ε Y p)
  · simp only [Pi.add_apply,Pi.sub_apply,sub_self,Pi.zero_apply,zero_add]
    exact tube_constant hs hr he hy x (hd.inv fun a => (hpos a).ne') (by intros a ha; simp [ho a ha])
  filter_upwards [hB] with y h
  intro p hp'
  have hc' := diskCutoff_one (p := tubeLabel ε Y p) (by linarith [(Real.sqrt_le_iff.mp hp').2])
  simp only [Pi.add_apply,Pi.sub_apply,F,h p hp',hB.self_of_nhds p hp',hc']
  ring

end Dust.Spectral.Spatial
