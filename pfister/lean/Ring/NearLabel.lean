import Ring.FreeLabel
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

def NearLabelPatch (hs : 3/2 < s) (r : ℝ) (x : E) (ε : ℝ) (Y : XY → XY)
    (f : E → XY → ℝ) : Prop :=
  ∃ A : E → Space → ℝ, (∀ᶠ z in 𝓝 x, LocalPatch hs 0 r z A) ∧ ∀ᶠ y in 𝓝 x, ∀ p,
    rad (tubeLabel ε Y p) ≤ 2 → A y p = f y (tubeLabel ε Y p)

variable {f g : E → XY → ℝ}

theorem NearLabelPatch.mul (hf : NearLabelPatch hs r x ε Y f) (hg : NearLabelPatch hs r x ε Y g) :
    NearLabelPatch hs r x ε Y (f*g) := by
  obtain ⟨A,ha,hA⟩ := hf
  obtain ⟨B,hb,hB⟩ := hg
  refine ⟨A*B,(ha.and hb).mono fun _ h => h.1.mul h.2,?_⟩
  filter_upwards [hA,hB] with y h k
  intro p hp
  simp [h p hp,k p hp]

theorem NearLabelPatch.add (hf : NearLabelPatch hs r x ε Y f) (hg : NearLabelPatch hs r x ε Y g) :
    NearLabelPatch hs r x ε Y (f+g) := by
  obtain ⟨A,ha,hA⟩ := hf
  obtain ⟨B,hb,hB⟩ := hg
  refine ⟨A+B,(ha.and hb).mono fun _ h => h.1.add h.2,?_⟩
  filter_upwards [hA,hB] with y h k
  intro p hp
  simp [h p hp,k p hp]
theorem NearLabelPatch.sub (hf : NearLabelPatch hs r x ε Y f) (hg : NearLabelPatch hs r x ε Y g) :
    NearLabelPatch hs r x ε Y (f-g) := by
  obtain ⟨A,ha,hA⟩ := hf
  obtain ⟨B,hb,hB⟩ := hg
  refine ⟨A-B,(ha.and hb).mono fun _ h => h.1.sub h.2,?_⟩
  filter_upwards [hA,hB] with y h k
  intro p hp
  simp [h p hp,k p hp]

theorem near_label_fixed (hs : 3/2 < s) (hr : 4 ≤ r) (he : ε ∈ Set.Ioc (0:ℝ) (1/24))
    (hy : BaselineChart Y) (x : E) {F : XY → ℝ} (hf : ContDiff ℝ ∞ F) :
    NearLabelPatch hs r x ε Y (fun _ => F) := by
  let G := fun a => diskCutoff a * F a
  have hz (a : XY) (ha : 3 < rad a) : G a = 0 := by
    have h : 9 ≤ a.1^2+a.2^2 := by
      by_contra! hh
      exact ha.not_ge (Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩)
    simp [G,diskCutoff_zero h]
  refine ⟨_,Eventually.of_forall (fun z => tube_profile_patch hs hr he hy z (diskCutoff_smooth.mul hf) hz),?_⟩
  filter_upwards with y
  intro p hp
  have h := (Real.sqrt_le_iff.mp hp).2
  rw [diskCutoff_one (by linarith : (tubeLabel ε Y p).1^2 + (tubeLabel ε Y p).2^2 ≤ 4),one_mul]


open Set
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096

theorem NearLabelPatch.at_center (hf : NearLabelPatch hs r x ε Y f) :
    LabelPatch hs r x ε Y f := by
  obtain ⟨A,ha,hA⟩ := hf
  exact ⟨A,ha.self_of_nhds,hA⟩

theorem NearLabelPatch.fst {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (hf : NearLabelPatch hs r x ε Y f) (a : P) :
    NearLabelPatch hs r (x,a) ε Y (f ∘ Prod.fst) := by
  obtain ⟨A,ha,hA⟩ := hf
  have ht : Tendsto Prod.fst (𝓝 (x,a)) (𝓝 x) := continuousAt_fst
  refine ⟨A ∘ Prod.fst,?_,ht.eventually hA⟩
  filter_upwards [ht.eventually ha] with z hz
  obtain ⟨B,hb,hB⟩ := hz
  have hu : Tendsto Prod.fst (𝓝 z) (𝓝 z.1) := continuousAt_fst
  exact ⟨B ∘ Prod.fst,hb.comp _ contDiffAt_fst,hu.eventually hB⟩

end Dust.Spectral.Spatial
namespace Dust.Spectral.Spatial
open Dust.Finite Dust.Clock Filter Topology Set
variable {s r ε : ℝ} {Y : XY → XY} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {f : E → XY → ℝ}
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096
theorem DiskFamily.near_patch (hs : 3/2 < s)
    (h : ∀ᶠ z in 𝓝 x, DiskFamily (show 1 < s by linarith) z f) (hr : 4 ≤ r)
    (hn : ∃ n : ℕ, s = n) (he : ε ∈ Ioc (0:ℝ) (1/24)) (hy : BaselineChart Y) :
    NearLabelPatch hs r x ε Y f := by
  obtain ⟨A,_,hA⟩ := h.self_of_nhds
  have ha : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ A z := by
    filter_upwards [h,hA.eventually_nhds] with z hz he'
    obtain ⟨B,hb,hB⟩ := hz
    apply hb.congr_of_eventuallyEq
    filter_upwards [he',hB] with y hy' hby
    exact diskValue_ext fun p hp => (hy' p hp).trans (hby p hp).symm
  obtain ⟨χ,hχ⟩ := trace_window
  obtain ⟨T,hT⟩ := turn_lift hs hn he hy χ
  let ht : 1 < s := by linarith
  let B := fun y => extendH ht (A y)
  let F := fun y p => χ.val p * (diskCutoff * turnScalar ht (B y)) (tubeLabel ε Y p)
  refine ⟨F,?_,?_⟩
  · filter_upwards [ha] with z haz
    have hd : ContDiffAt ℝ ∞ (fun y => T (B y)) z :=
      (T.comp (extendH ht)).contDiff.contDiffAt.comp z haz
    have hf : LocalPatch hs 4 r z F := by
      apply compact_patch_order (by linarith) hd
      filter_upwards with y
      refine ⟨hT (B y),fun p hp => ?_⟩
      unfold F
      rw [χ.zero (x := p) (fun h => (hr.trans hp).not_gt h.2),zero_mul]
    exact hf.forget_weight (by linarith)
  filter_upwards [hA] with y h
  intro p hp
  obtain ⟨hl,hu⟩ := tube_window_bounds he hy p hp
  have hz := (Real.sqrt_le_iff.mp hp).2
  unfold F
  rw [hχ _ hl hu,one_mul,Pi.mul_apply,diskCutoff_one (by linarith),one_mul]
  exact h _ hz

theorem near_free_label {bb : 1 < s-1} {Q : E → FreeArgs bb}
    (hr : 8 ≤ r) (hs : 3/2 < s-1) (hn : ∃ n : ℕ, s = n)
    (he : ε ∈ Ioc (0:ℝ) (1/24)) (hy : BaselineChart Y) (hq : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ Q z) :
    NearLabelPatch hs r x ε Y (fun y p => (freeVelocity bb (Q y) p).1) ∧
    NearLabelPatch hs r x ε Y (fun y p => (freeVelocity bb (Q y) p).2) ∧
    NearLabelPatch hs r x ε Y (fun y => freeWeight bb (Q y)) := by
  have hn' : ∃ n : ℕ, s-1 = n := by
    obtain ⟨n,rfl⟩ := hn
    cases n with
    | zero => norm_num at hs
    | succ n => exact ⟨n,by push_cast; ring⟩
  have ha : 1 < s := by linarith
  have vel {V : E → DiskH ha} (hv : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ V z) :
      NearLabelPatch hs r x ε Y (fun y => diskValue ha (V y)) := by
    let L := lowerDisk ha bb (by linarith)
    refine DiskFamily.near_patch hs ?_ (by linarith) hn' he hy
    filter_upwards [hv] with z hz
    exact ⟨L ∘ V,L.contDiff.contDiffAt.comp z hz,Eventually.of_forall
      fun y _ hp => lowerDisk_value ha bb (by linarith) (V y) hp⟩
  refine ⟨vel (hq.mono fun _ h => h.snd.fst),vel (hq.mono fun _ h => h.snd.snd),?_⟩
  let W := fun y => (diskArgs bb (Q y).1).2
  have hw : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ W z := by
    filter_upwards [hq] with z hz
    have h : ContDiffAt ℝ ∞ (fun y => diskArgs bb (Q y).1) z := hz.fst
    exact h.snd
  let L := (restrictH bb).comp
    ((realPlane bb).subtypeL.comp (vanish bb (closedRegion (3/2))ᶜ).subtypeL)
  refine DiskFamily.near_patch hs ?_ (by linarith) hn' he hy
  filter_upwards [hw] with z hz
  exact ⟨L ∘ W,L.contDiff.contDiffAt.comp z hz,Eventually.of_forall
    fun y _ hp => restrict_value bb (W y).val.property hp⟩

end Dust.Spectral.Spatial
