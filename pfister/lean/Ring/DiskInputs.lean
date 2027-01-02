import Ring.ProperForce

noncomputable section
open Dust.Finite MeasureTheory Metric
open scoped ContDiff
namespace Dust.Spectral
variable {r : ℝ} {u v : XY → XY} {w : XY → ℝ}
set_option maxHeartbeats 1400000

def SmallRestriction (hr : 1 < r-1) (δ : ℝ) (u : XY → XY) :=
  ∃ v x, ShapeRep hr v x ∧ ‖x‖ < δ ∧ Set.EqOn v u (closedRegion 2)

lemma zero_restriction (hr : 1 < r-1) {δ : ℝ} (hd : 0 < δ) :
    SmallRestriction hr δ 0 := by
  refine ⟨0,0,?_,by simpa using hd,Set.eqOn_refl _ _⟩
  intro p
  simp

theorem smooth_weight (h : 1 < r) (hw : ContDiff ℝ ∞ w)
    (hs : Function.support w ⊆ closedRegion (3/2)) : ∃ a, Represents h a w := by
  apply smooth_coord h (f := fun p => (w (xy p) : ℂ))
  · exact Complex.ofRealCLM.contDiff.comp (hw.comp xy.contDiff)
  · apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Plane) 2)
    intro p hp
    have hm : xy p ∈ Function.support w := by
      intro he
      exact hp (by simp [he])
    have hl : (xy p).1^2+(xy p).2^2 ≤ (3/2)^2 := hs hm
    rw [xy_norm_sq] at hl
    rw [mem_closedBall,dist_zero_right]
    nlinarith

lemma IntegralPair.restrict {h : 1 < r} {U V : XY → Scalar} (hi : IntegralPair h v w U V)
    (he : Set.EqOn v u (closedRegion 2)) : IntegralPair h u w U V := by
  have e (K : XY → Scalar) (p : XY) (hp : p ∈ closedRegion 2) :
      kernelAt v w K p =ᵐ[volume.restrict (closedRegion (3/2))] kernelAt u w K p := by
    filter_upwards [ae_restrict_mem (measurableSet_closedRegion (3/2))] with q hq
    have hq' : q ∈ closedRegion 2 := by
      change q.1^2+q.2^2 ≤ (3/2)^2 at hq
      change q.1^2+q.2^2 ≤ 2^2
      linarith
    simp only [kernelAt,sample,deform,he hp,he hq']
  obtain ⟨ha,hb,z,hz⟩ := hi
  refine ⟨fun p hp => (ha p hp).congr (e U p hp),fun p hp => (hb p hp).congr (e V p hp),z,?_⟩
  filter_upwards [hz] with p h
  intro hp
  simpa only [integrated,integral_congr_ae (e U _ hp),integral_congr_ae (e V _ hp)] using h hp

theorem smooth_disk_force (hr : 1 < r-1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {u : XY → XY} {w : XY → ℝ} {ε : ℝ},
      SmallRestriction hr δ u → ContDiff ℝ ∞ w → Function.support w ⊆ closedRegion (3/2) →
      0 < ε → ε < δ →
      let h : 1 < r := by linarith
      IntegralPair h u w (radialPart ε 1 0) (radialPart ε 0 1) ∧
      IntegralPair h u w (fun _ => flatX) (fun _ => flatZ) := by
  obtain ⟨d,hd,hD⟩ := proper_force hr
  refine ⟨d,hd,?_⟩
  rintro u w ε ⟨v,x,hx,hs,he⟩ hw hk hε hε'
  obtain ⟨a,ha⟩ := smooth_weight hr hw hk
  obtain ⟨f,g⟩ := hD hx hs ha hk hε hε'
  exact ⟨f.restrict he,g.restrict he⟩
end Dust.Spectral
