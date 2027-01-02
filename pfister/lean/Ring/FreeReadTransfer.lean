import Ring.StateCompatibility
import Ring.ArcExtend
import Ring.OrbitKick
import Ring.LowerGeometry

noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 4096

variable {s t ε : ℝ} {k : 1 < s} {l : 1 < t} {h : t ≤ s}
    {hs : 3/2 < s-1} {ht : 3/2 < t-1} {Y : XY → XY} {z : StateAt k}
    {u : ℝ × StateAt k → Motion hs} {φ : ℝ × StateAt k → SourceArray hs 8}
    {v : ℝ × StateAt l → Motion ht} {ψ : ℝ × StateAt l → SourceArray ht 8}

theorem extended_projected_chart (l : 1 < t) (h : t ≤ s)
    (hy : EqOn Y (vectorValue k (positionPart k z)) (closedRegion 2))
    (y : ℝ × StateAt k) {U : XY → XY}
    (hu : ExtendedMotion k (vectorValue k (positionPart k y.2)) U) :
    EqOn U (stateChart l Y (lowerState k l h z) (stateProjection k l h y)) (closedRegion 2) := by
  have hw := turn_agree (V := fun p : ℝ × StateAt k => positionPart k p.2)
    (x := ((0:ℝ),z)) hy y
  exact (hu.1.trans hw.symm).trans (stateChart_agree l h hy y)

private theorem kick_agree {W Z : XY → XY} (hw : EqOn W Z (closedRegion 2))
    (δ ε τ : ℝ) (H : Metric) (a : XY) (ha : rad a < 2) :
    kickForce δ ε τ W H 0 a = kickForce δ ε τ Z H 0 a := by
  have he : deform W =ᶠ[𝓝 a] deform Z := by
    filter_upwards [rad_cont.continuousAt.eventually (gt_mem_nhds ha)] with p hp
    exact congrArg (p + ·) (hw ((arc_disk (by norm_num)).mpr hp.le))
  simp only [kickForce,atMeridian,radiusAt,sectionVelocity,he.self_of_nhds,
    he.fderiv_eq (𝕜 := ℝ)]

private theorem kick_transfer_aux {W Z : XY → XY} (hw : EqOn Z W (closedRegion 2))
    {B C : Metric} (he : B = C) (δ ε τ : ℝ) (a : XY) (ha : rad a < 2) :
    kickForce δ ε τ W (poissonMetric C) 0 a = kickForce δ ε τ Z (poissonMetric B) 0 a := by
  subst C
  exact kick_agree hw.symm δ ε τ _ a ha

theorem StateAgreement.kick_transfer (ag : StateAgreement k l h hs ht ε Y z)
    (hy : EqOn Y (vectorValue k (positionPart k z)) (closedRegion 2))
    (high : SolvedTube hs 8 ε ((0:ℝ),z) (stateChart k Y z) Prod.fst (fun y => y.2.2) u φ)
    (low : SolvedTube ht 8 ε ((0:ℝ),lowerState k l h z) (stateChart l Y (lowerState k l h z))
      Prod.fst (fun y => y.2.2) v ψ) :
    ∀ᶠ y in 𝓝 ((0:ℝ),z), ∀ a, rad a < 2 →
      kickForce y.1 ε y.2.2 (stateChart l Y (lowerState k l h z) (stateProjection k l h y))
        (physicalBranch ht 8 (v (stateProjection k l h y)) (ψ (stateProjection k l h y))) 0 a =
      kickForce y.1 ε y.2.2 (stateChart k Y z y) (physicalBranch hs 8 (u y) (φ y)) 0 a := by
  filter_upwards [ag u φ v ψ high low] with y hy'
  exact kick_transfer_aux (stateChart_agree l h hy y) hy' y.1 ε y.2.2

variable {i : 1 < (4:ℝ)} {m : 4 ≤ s}
    {w : ℝ × StateAt i → Motion fourthOrder} {χ : ℝ × StateAt i → SourceArray fourthOrder 8}

theorem free_read_transfer (he : ε ∈ Ioc (0:ℝ) (1/24))
    (hy : EqOn Y (vectorValue k (positionPart k z)) (closedRegion 2))
    (ha : 5 ≤ s) (hp : 0 < z.2)
    (high : SolvedTube hs 8 ε ((0:ℝ),z) (stateChart k Y z) Prod.fst (fun y => y.2.2) u φ)
    (low : SolvedTube fourthOrder 8 ε ((0:ℝ),lowerState k i m z) (stateChart i Y (lowerState k i m z))
      Prod.fst (fun y => y.2.2) w χ) :
    ∀ᶠ y in 𝓝 ((0:ℝ),z), ∀ a, rad a < 2 →
      kickForce y.1 ε y.2.2 (stateChart i Y (lowerState k i m z) (stateProjection k i m y))
        (physicalBranch fourthOrder 8 (w (stateProjection k i m y)) (χ (stateProjection k i m y))) 0 a =
      kickForce y.1 ε y.2.2 (stateChart k Y z y) (physicalBranch hs 8 (u y) (φ y)) 0 a :=
  (state_compatibility i m hs fourthOrder ha rfl he hy hp).kick_transfer hy high low

end Dust.Spectral.Spatial
