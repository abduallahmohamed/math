import Ring.NearGeometry
import Ring.FreeKickFamily
import Ring.NearClock
import Ring.NearMetric
import Ring.NearLabel
import Ring.PatchPhysical
import Ring.PatchInverse
import Ring.TubeAssembly

noncomputable section
open Dust.Finite Dust.Clock Dust.RelMotion Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 800000

variable {s r ε : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {Y : XY → XY} {δ L : E → ℝ}

variable {hs : 3/2 < s} {f : E → XY → ℝ}

theorem near_label_clock_rate {R : E → XY → ℝ} {V : E → XY → XY}
    {H : E → XY → Tensor} (hr : 4 ≤ r) (he : ε ∈ Ioc 0 (1/24)) (hy : BaselineChart Y)
    (hd : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ δ z) (hl : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ L z) (h0 : δ x = 0)
    (hR : NearLabelPatch hs r x ε Y R) (hc : ContDiff ℝ ∞ (R x))
    (hp : ∀ a, rad a ≤ 3 → 0 < R x a)
    (h1 : NearLabelPatch hs r x ε Y (fun y p => (V y p).1))
    (h2 : NearLabelPatch hs r x ε Y (fun y p => (V y p).2))
    (hH : ∀ i j, NearLabelPatch hs r x ε Y (fun y p => H y p i j)) :
    NearLabelPatch hs r x ε Y (fun y p => rateAt (δ y) (R y p) (L y) (V y p) (H y p)) ∧
    ∀ i j, NearLabelPatch hs r x ε Y (fun y p => (RelMotion.perturbed (δ y) (H y p))⁻¹ i j) := by
  obtain ⟨T,hT,hpos,hi,hTr⟩ := hR.positive_extension hr he hy hc hp
  obtain ⟨U,hU,hU'⟩ := h1
  obtain ⟨W,hW,hW'⟩ := h2
  choose A hA using hH
  let v := fun y p => (U y p,W y p)
  let G : E → Space → Tensor := fun y p i j => A i j y p
  have hr' : 1 ≤ r := by linarith
  have hA' := eventually_all.mpr fun i => eventually_all.mpr fun j => (hA i j).1
  have hcoeff := (((hd.and hT).and (hU.and hW)).and hA').mono fun _ h =>
    patch_coefficients (V := v) (H := G) hr' h.1.1.1 h.1.1.2 h.1.2.1 h.1.2.2 h.2
  have hci : LocalPatch hs 0 r x (fun _ p => (coeffC (δ x) (T x p) (G x p))⁻¹) := by
    simp only [h0,coeffC_zero,← inv_pow]
    exact hi.sq
  have hrate := near_patch_clock hr' hd hl h0 (hcoeff.mono fun _ h => h.1)
    (hcoeff.mono fun _ h => h.2.1) (hcoeff.mono fun _ h => h.2.2.1) (by simp [h0])
    (by intro p; simpa [h0] using sq_pos_of_pos (hpos p)) hci
  have hinv := near_patch_inverse (G := fun y p => RelMotion.perturbed (δ y) (G y p)) hr' (hcoeff.mono fun _ h => h.2.2.2)
    (by intro p; rw [h0,perturbed_zero,flat_det])
  have hG : ∀ᶠ y in 𝓝 x, ∀ p, rad (tubeLabel ε Y p) ≤ 2 → G y p = H y (tubeLabel ε Y p) := by
    filter_upwards [eventually_all.mpr fun i => eventually_all.mpr fun j => (hA i j).2] with y hy'
    intro p hp'
    exact Matrix.ext fun i j => hy' i j p hp'
  constructor
  · refine ⟨fun y p => rateAt (δ y) (T y p) (L y) (v y p) (G y p),hrate.mono fun _ h => h.2,?_⟩
    filter_upwards [hTr,hU',hW',hG] with y hyT hyU hyW hyG
    intro p h
    have hv : v y p = V y (tubeLabel ε Y p) := Prod.ext (hyU p h) (hyW p h)
    rw [hyT p h,hv,hyG p h]
  · intro i j
    refine ⟨_,hinv.mono fun _ h => h i j,?_⟩
    filter_upwards [hG] with y hyG
    intro p h
    rw [hyG p h]

theorem NearLabelPatch.disk_near (h : NearLabelPatch hs r x ε Y f) (hr : 1 ≤ r)
    (hn : ∃ n : ℕ, s = n) (he : ε ∈ Ioc (0:ℝ) (1/24)) (hy : BaselineChart Y) :
    ∀ᶠ z in 𝓝 x, DiskFamily (show 1 < s by linarith) z f := by
  obtain ⟨A,ha,hA⟩ := h
  filter_upwards [ha,hA.eventually_nhds] with z hz heq
  exact LabelPatch.disk (hs := hs) (r := r) ⟨A,hz,heq⟩ hr hn he hy

variable {k : 1 < s} {W V : E → XY → XY} {τ : E → ℝ} {U : E → Metric}

set_option synthInstance.maxSize 4096

/-- One unrestricted force representative is smooth throughout a neighborhood.
The zero value of δ is imposed only at the original center. -/
theorem near_free_kick_family (b : 3/2 < s) (hn : ∃ n : ℕ, s = n)
    (he : ε ∈ Ioc (0:ℝ) (1/24)) (hy : BaselineChart (W x))
    (hd : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ δ z) (h0 : δ x = 0)
    (hl : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ (fun y => Real.sqrt (τ y / ε)) z)
    (hx : ∀ᶠ z in 𝓝 x, DiskFamily k z (fun y p => (deform (W y) p).1))
    (hv : ∀ᶠ z in 𝓝 x, DiskFamily k z (fun y p => (V y p).1) ∧
      DiskFamily k z (fun y p => (V y p).2))
    (hU : ∀ᶠ z in 𝓝 x, ∀ i j, DiskFamily k z (fun y q => onRing ε (W y) (U y) q i j))
    (hj : ∀ᶠ z in 𝓝 x, ∀ a i j, DiskFamily k z (fun y q =>
      partialD a (fun p => U y p i j) (atMeridian ε (W y) q))) :
    ∃ K : E → DiskVector k, (∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ K z) ∧ ∀ᶠ y in 𝓝 x,
      EqOn (vectorValue k (K y)) (independentKick (δ y) ε (τ y) (W y) (V y) (U y))
        (closedRegion 2) := by
  have hr : (4:ℝ) ≤ 8 := by norm_num
  have hc (c : ℝ) := near_label_fixed b hr he hy x (contDiff_const (c := c))
  let R := fun y => radiusAt ε (W y)
  let H := fun y => onRing ε (W y) (U y)
  have hR : NearLabelPatch b 8 x ε (W x) R :=
    (hc 1).add ((hc ε).mul (DiskFamily.near_patch b hx hr hn he hy))
  have hC : ContDiff ℝ ∞ (R x) := by
    have hX : ContDiff ℝ ∞ (deform (W x)) := contDiff_id.add hy.smooth
    exact contDiff_const.add (contDiff_const.mul hX.fst)
  have h1 := DiskFamily.near_patch b (hv.mono fun _ h => h.1) hr hn he hy
  have h2 := DiskFamily.near_patch b (hv.mono fun _ h => h.2) hr hn he hy
  obtain ⟨hb,hI⟩ := near_label_clock_rate (V := V) (H := H) hr he hy hd hl h0 hR hC
    (fun _ h => meridian_positive hy he h) h1 h2
    (fun i j => DiskFamily.near_patch b (hU.mono fun _ h => h i j) hr hn he hy)
  have hI' := eventually_all.mpr fun i => eventually_all.mpr fun j =>
    (hI i j).disk_near (by norm_num) hn he hy
  have hdata : ∀ᶠ z in 𝓝 x, FreeKickData k z ε W V δ τ U := by
    filter_upwards [hd,hx,hv,hb.disk_near (by norm_num) hn he hy,hI',hj] with z d a v c m j
    exact ⟨d,a,v,c,m,j⟩
  obtain ⟨K,hK⟩ := free_kick_smooth_near b hn he hy hdata
  exact ⟨K,hK.mono fun _ h => h.1,hK.mono fun _ h => h.2⟩

end Dust.Spectral.Spatial
