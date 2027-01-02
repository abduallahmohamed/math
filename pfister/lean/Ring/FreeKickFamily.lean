import Ring.FreeKick
import Ring.RegularFamily

noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial

set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 4096
variable {s ε : ℝ} {k : 1 < s} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {W V : E → XY → XY} {δ τ : E → ℝ} {U : E → Metric}

/-- These data can be supplied with one fixed reference chart at every nearby
state. In particular the current state need not have zero gravitational parameter. -/
structure FreeKickData (k : 1 < s) (x : E) (ε : ℝ) (W V : E → XY → XY)
    (δ τ : E → ℝ) (U : E → Metric) : Prop where
  parameter : ContDiffAt ℝ ∞ δ x
  position : DiskFamily k x (fun y p => (deform (W y) p).1)
  velocity : DiskFamily k x (fun y p => (V y p).1) ∧ DiskFamily k x (fun y p => (V y p).2)
  rate : DiskFamily k x (fun y p => RelMotion.rateAt (δ y) (radiusAt ε (W y) p)
    (Real.sqrt (τ y / ε)) (V y p) (onRing ε (W y) (U y) p))
  inverse : ∀ i j, DiskFamily k x (fun y p =>
    (RelMotion.perturbed (δ y) (onRing ε (W y) (U y) p))⁻¹ i j)
  jet : ∀ a i j, DiskFamily k x (fun y q =>
    partialD a (fun p => U y p i j) (atMeridian ε (W y) q))

theorem FreeKickData.family {Y : XY → XY} (d : FreeKickData k x ε W V δ τ U)
    (b : 3/2 < s) (hn : ∃ n : ℕ, s = n)
    (he : ε ∈ Ioc (0:ℝ) (1/24)) (hy : BaselineChart Y) :
    ∃ K : E → DiskVector k, ContDiffAt ℝ ∞ K x ∧ ∀ᶠ y in 𝓝 x,
      EqOn (vectorValue k (K y)) (independentKick (δ y) ε (τ y) (W y) (V y) (U y))
        (closedRegion 2) := by
  have hr : (4:ℝ) ≤ 8 := by norm_num
  have hc (c : ℝ) := label_fixed b hr he hy x (contDiff_const (c := c))
  let R := fun y => radiusAt ε (W y)
  let H := fun y => onRing ε (W y) (U y)
  have hR : LabelPatch b 8 x ε Y R :=
    (hc 1).add ((hc ε).mul (d.position.patch b hr hn he hy))
  have h1 := d.velocity.1.patch b hr hn he hy
  have h2 := d.velocity.2.patch b hr hn he hy
  have hb := d.rate.patch b hr hn he hy
  have hI (i j) := (d.inverse i j).patch b hr hn he hy
  have hd := d.parameter
  have hj := d.jet
  obtain ⟨f,g⟩ := label_force (U := U) (I := fun y p => (RelMotion.perturbed (δ y) (H y p))⁻¹)
    (P := fun y => atMeridian ε (W y)) (V := V) hr hd hR hb h1 h2 hI
    (fun a i j => (hj a i j).patch b hr hn he hy)
  obtain ⟨A,hA,eA⟩ := f.disk (by norm_num) hn he hy
  obtain ⟨B,hB,eB⟩ := g.disk (by norm_num) hn he hy
  refine ⟨fun y => (A y,B y),hA.prodMk hB,?_⟩
  filter_upwards [eA,eB] with y ha hb'
  intro p hp
  exact Prod.ext (ha p hp) (hb' p hp)

/-- Agreement on the disk makes all local representatives agree on overlaps. -/
theorem free_kick_smooth_near {Y : XY → XY} (b : 3/2 < s) (hn : ∃ n : ℕ, s = n)
    (he : ε ∈ Ioc (0:ℝ) (1/24)) (hy : BaselineChart Y)
    (hd : ∀ᶠ y in 𝓝 x, FreeKickData k y ε W V δ τ U) :
    ∃ K : E → DiskVector k, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ K y ∧
      EqOn (vectorValue k (K y)) (independentKick (δ y) ε (τ y) (W y) (V y) (U y))
        (closedRegion 2) := by
  obtain ⟨K,_,hK⟩ := hd.self_of_nhds.family b hn he hy
  refine ⟨K,?_⟩
  filter_upwards [hd,hK.eventually_nhds] with y dy ey
  obtain ⟨L,hL,eL⟩ := dy.family b hn he hy
  refine ⟨hL.congr_of_eventuallyEq ?_,ey.self_of_nhds⟩
  filter_upwards [ey,eL] with z hz hez
  exact vectorValue_ext (hz.trans hez.symm)

/-- Force on independent position and velocity inputs. No reflection or
relation between the velocity and the angular derivative is required. -/
theorem free_kick_family (b : 3/2 < s) (hn : ∃ n : ℕ, s = n)
    (he : ε ∈ Ioc (0:ℝ) (1/24)) (hy : BaselineChart (W x))
    (hd : ContDiffAt ℝ ∞ δ x) (h0 : δ x = 0)
    (hl : ContDiffAt ℝ ∞ (fun y => Real.sqrt (τ y / ε)) x)
    (hx : DiskFamily k x (fun y p => (deform (W y) p).1))
    (hv : DiskFamily k x (fun y p => (V y p).1) ∧ DiskFamily k x (fun y p => (V y p).2))
    (hU : ∀ i j, DiskFamily k x (fun y q => onRing ε (W y) (U y) q i j))
    (hj : ∀ a i j, DiskFamily k x (fun y q =>
      partialD a (fun p => U y p i j) (atMeridian ε (W y) q))) :
    ∃ K : E → DiskVector k, ContDiffAt ℝ ∞ K x ∧ ∀ᶠ y in 𝓝 x,
      EqOn (vectorValue k (K y)) (independentKick (δ y) ε (τ y) (W y) (V y) (U y))
        (closedRegion 2) := by
  have hr : (4:ℝ) ≤ 8 := by norm_num
  have hc (c : ℝ) := label_fixed b hr he hy x (contDiff_const (c := c))
  let R := fun y => radiusAt ε (W y)
  let H := fun y => onRing ε (W y) (U y)
  have hR : LabelPatch b 8 x ε (W x) R :=
    (hc 1).add ((hc ε).mul (hx.patch b hr hn he hy))
  have hC : ContDiff ℝ ∞ (R x) := by
    have hX : ContDiff ℝ ∞ (deform (W x)) := contDiff_id.add hy.smooth
    exact contDiff_const.add (contDiff_const.mul hX.fst)
  have h1 := hv.1.patch b hr hn he hy
  have h2 := hv.2.patch b hr hn he hy
  obtain ⟨hb,hI⟩ := label_clock_rate (V := V) (H := H) hr he hy hd hl h0 hR hC
    (fun _ h => meridian_positive hy he h) h1 h2 (fun i j => (hU i j).patch b hr hn he hy)
  have d : FreeKickData k x ε W V δ τ U :=
    ⟨hd,hx,hv,hb.disk (by norm_num) hn he hy,
      fun i j => (hI i j).disk (by norm_num) hn he hy,hj⟩
  exact d.family b hn he hy

end Dust.Spectral.Spatial
