import Ring.DiskDensity
import Ring.ForceUnique
import Ring.RestrictionForce
import Ring.FlatBalance

noncomputable section
open Dust.Finite Dust.Clock Set MeasureTheory Filter Topology Metric
namespace Dust.Spectral
variable {r : ℝ} {n : ℕ}
set_option maxHeartbeats 1000000

def referenceInput (hr : 1 < r-1) : DiskInput hr := (0,diskDensity hr)
def referenceCap (hr : 1 < r-1) := ‖diskDensity hr‖ + 1

lemma reference_cap (hr : 1 < r-1) :
    ‖(diskArgs hr (referenceInput hr)).2‖ < referenceCap hr :=
  lt_add_one _

lemma reference_zero (hr : 1 < r-1) {η : ℝ} (hη : 0 < η) :
    ‖(diskArgs hr (referenceInput hr)).1‖ < η := by
  change ‖(0 : DiskVector (show 1 < r by linarith))‖ < η
  rwa [norm_zero]

lemma reference_agrees (hr : 1 < r-1) (hn : r ≤ 2*n) :
    let h : 1 < r := by linarith
    let f := restrictedFlat hr hn (referenceCap hr)
    ContDiffAt ℝ 1 f (referenceInput hr) ∧
    DiskForceEq h (diskResult h (f (referenceInput hr))) 0 density (flatPart 1 0) (flatPart 0 1) := by
  intro h f
  obtain ⟨η,hη,hc⟩ := restricted_c1 hr hn (referenceCap hr)
  obtain ⟨_,_,he⟩ := hc.exists
  obtain ⟨_,hf,_,hv⟩ := he (referenceInput hr) (reference_zero hr hη) (reference_cap hr)
  have hu : vectorValue h (diskArgs hr (referenceInput hr)).1 = 0 := by
    change vectorValue h 0 = 0
    funext x
    simp [vectorValue,diskValue]
  have hw : weightValue hr (diskArgs hr (referenceInput hr)).2 = density := diskDensity_eq hr
  rw [hu,hw] at hv
  exact ⟨hf,hv⟩

theorem reference_force (hr : 1 < r-1) (hn : r ≤ 2*n) :
    let h : 1 < r := by linarith
    let z := diskResult h (restrictedFlat hr hn (referenceCap hr) (referenceInput hr))
    ∀ x ∈ closedRegion 2, vectorValue h z x = speedSq x • x := by
  intro h z
  have he : (fun p => vectorValue h z (Finite.xy p)) =ᵐ[volume.restrict (closedBall (0:Plane) 2)]
      (fun p => speedSq (Finite.xy p) • Finite.xy p) := by
    apply (ae_restrict_iff' measurableSet_closedBall).mpr
    filter_upwards [(reference_agrees hr hn).2] with p hp
    intro hq
    have hs := (in_disk p).mpr hq
    have hz : deform 0 (Finite.xy p) = Finite.xy p := by simp [deform]
    exact (hp hs).trans (by rw [hz]; exact Prod.ext (flat_force _ hs).1 (flat_force _ hs).2)
  have hd : closedBall (0:Plane) 2 ⊆ closure (interior (closedBall 0 2)) := by
    rw [interior_closedBall _ (by norm_num),closure_ball _ (by norm_num)]
  have hc := (speed_smooth.continuous.comp Finite.xy.continuous).smul Finite.xy.continuous
  have he' := Measure.eqOn_of_ae_eq he (vector_cont h z).continuousOn hc.continuousOn hd
  intro x hx
  obtain ⟨p,rfl⟩ := Finite.xy.surjective x
  exact he' ((in_disk p).mp hx)

theorem reference_limit (hr : 1 < r-1) (hn : r ≤ 2*n) :
    RestrictedJetLimit (restrictedRing hr hn (referenceCap hr))
      (restrictedFlat hr hn (referenceCap hr)) (referenceInput hr) := by
  have ha : 0 < referenceCap hr := by unfold referenceCap; positivity
  obtain ⟨η,hη,h⟩ := restricted_limit hr hn ha
  exact h _ (reference_zero hr hη) (reference_cap hr)
end Dust.Spectral
