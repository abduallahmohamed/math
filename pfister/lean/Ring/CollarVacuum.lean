import Ring.PositiveCollar
import Ring.FiniteSlice
noncomputable section
open Dust.Finite Dust.Clock MeasureTheory Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 430000
variable {s ε : ℝ} {Y : XY → XY}

open Dust.Spin Dust.RelMotion
set_option maxHeartbeats 650000

theorem collar_vacuum {W : XY → XY} (he : ε ∈ Ioc (0:ℝ) (1/24))
    (hw : ChartOK W) (hd : Continuous (deform W)) {p : XY} (hp : 3/2 < rad p) (hq : rad p ≤ 2)
    (δ t : ℝ) (U : Metric) :
    ∀ᶠ x in 𝓝 (atMeridian ε W p), spatialMatterRhs δ ε t W U x = 0 := by
  let S := deform W '' closedRegion (3/2)
  have hs : IsClosed S := ((compact_closedRegion _).image hd).isClosed
  have hc : Continuous (sectionAt ε) := by unfold sectionAt cylR; fun_prop
  have hx : sectionAt ε (atMeridian ε W p) ∉ S := by
    rintro ⟨a,ha,heq⟩
    have hh := chart_section he hw (atMeridian ε W p)
    rw [← heq,slice_meridian_label hw he (slice_meridian_positive hw he (by linarith))] at hh
    have hap : a = p := (Function.leftInverse_invFun hw.1.1 a).symm.trans hh
    subst a
    exact hp.not_ge (Real.sqrt_le_iff.mpr ⟨by norm_num,ha⟩)
  filter_upwards [hc.continuousAt.eventually (hs.isOpen_compl.mem_nhds hx)] with x h
  have hz : density (sectionAt ε (revolve ε (undo W) x)) = 0 := by
    rw [← chart_section he hw]
    by_contra hn
    exact h ⟨_,density_support hn,Function.rightInverse_invFun hw.1.2 _⟩
  apply Matrix.ext
  intro i j
  simp [spatialMatterRhs,spatialScaledDensity,spatialDensity,scaledDensity,matterRhs,hz]

def VacuumRegular (δ ε t : ℝ) (W : XY → XY) (U : Metric) : Prop :=
  ∀ x, (∀ᶠ y in 𝓝 x, spatialMatterRhs δ ε t W U y = 0) →
    ∀ᶠ y in 𝓝 x, ∀ i j, ContDiffAt ℝ ∞ (fun q => U q i j) y

end Dust.Spectral.Spatial
