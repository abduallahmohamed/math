import Ring.TraceMetric
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 280000

open Filter Topology
variable {s : ℝ}

open Dust.Finite Dust.Clock

def meridianPoint (p : Space) : Space := ![cylR p,0,p 2]

def CylinderTrace (h : 3/2 < s-1) : Prop :=
  ∃ T : Coeff →L[ℝ] Coeff, ∀ a (p : Domain),
    (sobolevEmbed h (T a) p).im = 0 ∧
    (4 ≤ radial p.ofLp → sobolevEmbed h (T a) p = 0) ∧
    (1/2 ≤ cylR p.ofLp → radial p.ofLp ≤ 2 → sobolevEmbed h (T a) p =
      (scalar (by linarith : 3/2 < s) a (meridianPoint p.ofLp) : ℂ))

theorem meridian_fixed {ε : ℝ} {Y : XY → XY} (he : ε ∈ Set.Ioc (0:ℝ) (1/24))
    (hy : BaselineChart Y) (p : Space) :
    atMeridian ε Y (tubeLabel ε Y p) = meridianPoint p := by
  unfold atMeridian tubeLabel meridianPoint
  rw [← undo_section he hy,hy.small.right,section_radius he.1]
  have hz : ε * (sectionAt ε p).2 = p 2 := mul_div_cancel₀ _ he.1.ne'
  rw [hz]

theorem tube_window_bounds {ε : ℝ} {Y : XY → XY}
    (he : ε ∈ Set.Ioc (0:ℝ) (1/24)) (hy : BaselineChart Y) (p : Space)
    (h : rad (tubeLabel ε Y p) ≤ 2) : 1/2 ≤ cylR p ∧ radial p ≤ 2 := by
  constructor
  all_goals
    let z := sectionAt ε p
    have hz : rad z ≤ 3 := by
      by_contra! hh
      have hf : deform Y z = z := by simp [deform,hy.outside z hh]
      have hq : undo Y z = z := by simpa only [hf] using hy.small.left z
      change rad (sectionAt ε (revolve ε (undo Y) p)) ≤ 2 at h
      rw [revolve_fixed he.1 hq] at h
      exact hh.not_ge (h.trans (by norm_num))
    have hsq : z.1^2 + z.2^2 ≤ 3^2 := (Real.sqrt_le_iff.mp hz).2
    have hb : -3 ≤ z.1 := by nlinarith [sq_nonneg z.2]
    have hc : z.1 ≤ 3 := by nlinarith [sq_nonneg z.2]
    have hx : 1 + ε*z.1 = cylR p := section_radius he.1 _
  · nlinarith [he.1,he.2]
  have hv : cylR p ≤ 3/2 := by nlinarith [he.1,he.2]
  have hw : ε*z.2 = p 2 := mul_div_cancel₀ _ he.1.ne'
  have hb' : -3 ≤ z.2 := by nlinarith [sq_nonneg z.1]
  have hc' : z.2 ≤ 3 := by nlinarith [sq_nonneg z.1]
  have ht : (p 2)^2 ≤ 1 := by
    have hl : -1 ≤ p 2 := by nlinarith [he.1,he.2]
    have hu : p 2 ≤ 1 := by nlinarith [he.1,he.2]
    nlinarith
  have hh : (p 0)^2 + (p 1)^2 ≤ (3/2)^2 := (Real.sqrt_le_iff.mp hv).2
  change Real.sqrt ((p 0)^2 + (p 1)^2 + (p 2)^2) ≤ 2
  apply Real.sqrt_le_iff.mpr
  exact ⟨by norm_num,by linarith⟩

theorem cylinder_trace_suffices {hs : 3/2 < s-1} {ε : ℝ} {Y : XY → XY}
    (he : ε ∈ Set.Ioc (0:ℝ) (1/24)) (hy : BaselineChart Y) (ht : CylinderTrace hs) :
    MeridianTrace hs ε Y := by
  obtain ⟨T,hT⟩ := ht
  refine ⟨T,fun a p => ⟨(hT a p).1,(hT a p).2.1,?_⟩⟩
  intro h
  rw [meridian_fixed he hy]
  apply (hT a p).2.2
  · exact (tube_window_bounds he hy _ h).1
  · exact (tube_window_bounds he hy _ h).2

end Dust.Spectral.Spatial
