import Ring.NearLabel
import Ring.LabelPositive
import Ring.TurnChart
import Ring.DiskFamilyDeriv
import Ring.LabelGeometry
noncomputable section
open Dust.Finite Dust.Clock MeasureTheory Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 430000
variable {s ε : ℝ} {Y : XY → XY}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {h : 1 < s} {V : E → DiskVector h}

section
variable {r : ℝ} {hs : 3/2 < s} {W : E → XY → XY}

private theorem near_label_geometry (hr : 4 ≤ r) (he : ε ∈ Set.Ioc (0:ℝ) (1/24))
    (hy : BaselineChart (W x))
    (hx : NearLabelPatch hs r x ε (W x) (fun y a => (deform (W y) a).1))
    (h11 : NearLabelPatch hs r x ε (W x) (fun y a => (fderiv ℝ (deform (W y)) a (1,0)).1))
    (h12 : NearLabelPatch hs r x ε (W x) (fun y a => (fderiv ℝ (deform (W y)) a (0,1)).1))
    (h21 : NearLabelPatch hs r x ε (W x) (fun y a => (fderiv ℝ (deform (W y)) a (1,0)).2))
    (h22 : NearLabelPatch hs r x ε (W x) (fun y a => (fderiv ℝ (deform (W y)) a (0,1)).2)) :
    NearLabelPatch hs r x ε (W x) (fun y => radiusAt ε (W y)) ∧
      NearLabelPatch hs r x ε (W x) (fun y => areaAt (W y)) := by
  have hc (c : ℝ) := near_label_fixed hs hr he hy x (contDiff_const (c := c))
  refine ⟨(hc 1).add ((hc ε).mul hx),?_⟩
  · change NearLabelPatch hs r x ε (W x) (fun y a => areaAt (W y) a)
    simp only [areaAt,det_xy]
    exact (h11.mul h22).sub (h12.mul h21)
end

theorem near_turn_geometry {r : ℝ} (hr : 4 ≤ r) (hs : 3/2 < s-1) (hs' : 1 < s-2)
    (hn : ∃ n : ℕ, s = n) (he : ε ∈ Ioc (0:ℝ) (1/24)) (hy : BaselineChart Y)
    (hv : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ V z) (ha : EqOn Y (vectorValue h (V x)) (closedRegion 2)) :
    let W := turnChart h Y x V
    NearLabelPatch hs r x ε (W x) (fun y => radiusAt ε (W y)) ∧
      NearLabelPatch hs r x ε (W x) (fun y => areaAt (W y)) := by
  have hn' : ∃ n : ℕ, s-1 = n := by
    obtain ⟨n,rfl⟩ := hn
    cases n with
    | zero => norm_num at hs
    | succ n => exact ⟨n,by push_cast; ring⟩
  intro W
  have hb : BaselineChart (W x) := by rw [show W x = Y from turn_origin Y x V]; exact hy
  obtain ⟨a,ha'⟩ := smooth_disk h (contDiff_fst (E := ℝ) (F := ℝ))
  obtain ⟨b,hb'⟩ := smooth_disk h (contDiff_snd (E := ℝ) (F := ℝ))
  have hf : ∀ᶠ z in 𝓝 x, DiskFamily h z (fun y p => (deform (W y) p).1) := by
    filter_upwards [hv] with z hz
    refine ⟨fun y => a + (V y).1,contDiffAt_const.add hz.fst,?_⟩
    filter_upwards with y
    intro p hp
    unfold W
    rw [deform,turn_agree ha y hp,Prod.fst_add,← ha' p hp]
    simp [diskValue,vectorValue]
  have hg : ∀ᶠ z in 𝓝 x, DiskFamily h z (fun y p => (deform (W y) p).2) := by
    filter_upwards [hv] with z hz
    refine ⟨fun y => b + (V y).2,contDiffAt_const.add hz.snd,?_⟩
    filter_upwards with y
    intro p hp
    unfold W
    rw [deform,turn_agree ha y hp,Prod.snd_add,← hb' p hp]
    simp [diskValue,vectorValue]
  have hd (y : E) : ContDiff ℝ 1 (deform (W y)) := turn_c1 hs' hy x V y
  have hf' (i : Fin 2) : NearLabelPatch hs r x ε (W x)
      (fun y p => (fderiv ℝ (deform (W y)) p (Finite.xy (Spectral.axes i))).1) := by
    have e (y : E) : labelDir (Finite.xy (Spectral.axes i)) (fun p => (deform (W y) p).1) =
        fun p => (fderiv ℝ (deform (W y)) p (Finite.xy (Spectral.axes i))).1 := by
      funext p
      unfold labelDir
      rw [((hd y).differentiable one_ne_zero p).hasFDerivAt.fst.fderiv]
      rfl
    apply (congrArg (NearLabelPatch hs r x ε (W x)) (funext e)).mp
    exact DiskFamily.near_patch hs (hf.mono fun _ hz =>
      hz.deriv hs (Eventually.of_forall fun y => (hd y).fst) i) hr hn' he hb
  have hg' (i : Fin 2) : NearLabelPatch hs r x ε (W x)
      (fun y p => (fderiv ℝ (deform (W y)) p (Finite.xy (Spectral.axes i))).2) := by
    have e (y : E) : labelDir (Finite.xy (Spectral.axes i)) (fun p => (deform (W y) p).2) =
        fun p => (fderiv ℝ (deform (W y)) p (Finite.xy (Spectral.axes i))).2 := by
      funext p
      unfold labelDir
      rw [((hd y).differentiable one_ne_zero p).hasFDerivAt.snd.fderiv]
      rfl
    apply (congrArg (NearLabelPatch hs r x ε (W x)) (funext e)).mp
    exact DiskFamily.near_patch hs (hg.mono fun _ hz =>
      hz.deriv hs (Eventually.of_forall fun y => (hd y).snd) i) hr hn' he hb
  apply near_label_geometry hr he hb
    (DiskFamily.near_patch hs (hf.mono fun _ hz => hz.lower hs) hr hn' he hb)
  · simpa only [xy_axes.1] using hf' 0
  · simpa only [xy_axes.2] using hf' 1
  · simpa only [xy_axes.1] using hg' 0
  · simpa only [xy_axes.2] using hg' 1

variable {r : ℝ} {hs : 3/2 < s} {f : E → XY → ℝ}

theorem NearLabelPatch.positive_extension (hf : NearLabelPatch hs r x ε Y f)
    (hr : 4 ≤ r) (he : ε ∈ Set.Ioc (0:ℝ) (1/24)) (hy : BaselineChart Y)
    (h0 : ContDiff ℝ ∞ (f x)) (hp : ∀ a, rad a ≤ 3 → 0 < f x a) :
    ∃ A : E → Space → ℝ, (∀ᶠ z in 𝓝 x, LocalPatch hs 0 r z A) ∧ (∀ p, 0 < A x p) ∧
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
  have hc (z : E) : LocalPatch hs 0 r z (fun _ => B x) := by
    obtain ⟨C,_,hC⟩ := hb.self_of_nhds
    exact ⟨fun _ => C x,contDiffAt_const,Eventually.of_forall fun _ => hC.self_of_nhds⟩
  have hA := hb.mono fun z hz => (hz.sub (hc z)).add (tube_constant hs hr he hy z hd ho)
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

