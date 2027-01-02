import Ring.OrbitSplit
import Ring.ArcExtend
noncomputable section
open Dust.Finite Dust.Clock MeasureTheory Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 430000
variable {s ε : ℝ} {Y : XY → XY}

set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
variable {k : 1 < s} {z : StateAt k} {hs : 3/2 < s-1}
    {v : ℝ × StateAt k → Motion hs} {φ : ℝ × StateAt k → SourceArray hs 8}

def CollarSmooth (δ ε t : ℝ) (W : XY → XY) (U : Metric) : Prop :=
  ∀ (r : CollarRadius) (s : ℝ), ∀ᶠ p in 𝓝 (r.val,fullState W r.val s),
    ContDiffAt ℝ ∞ (Function.uncurry (orbitField δ ε t U)) p

theorem positive_collar (k : 1 < s) (hs : 3/2 < s-1) (ha : 1 < s-4) (hn : ∃ n : ℕ, s = n) :
    ∃ T ∈ 𝓝 (0 : StateAt k), ∀ z ∈ T, ∀ ε ∈ Ioc (0:ℝ) (1/24), ∀ Y : XY → XY,
      BaselineChart Y → ChartMirror Y → 0 < z.2 →
      EqOn Y (vectorValue k (positionPart k z)) (closedRegion 2) →
      ∀ v φ, SolvedTube hs 8 ε ((0:ℝ),z) (stateChart k Y z) Prod.fst (fun y => y.2.2) v φ →
      ∀ᶠ y in 𝓝 ((0:ℝ),z),
        let B := fun q => branchMetric hs 8 (v q) (φ q)
        RepresentsMotion k ε Y z B y 0 →
        CollarSmooth y.1 ε y.2.2 (stateChart k Y z y) (poissonMetric (B y)) →
        ∃ U, ExtendedMotion k (vectorValue k (positionPart k y.2)) U := by
  have ha' : 1 < s-2 := by linarith
  obtain ⟨δ,hd,ext⟩ := orbit_extension
  obtain ⟨T,hT,S,hS,ctrl⟩ := kick_tube k ha' hd
  refine ⟨interior T,interior_mem_nhds.mpr hT,?_⟩
  intro z hz ε he Y hy hm hp heq v φ h
  have ht : ∀ᶠ y in 𝓝 ((0:ℝ),z), y.2 ∈ T :=
    continuousAt_snd.eventually (mem_interior_iff_mem_nhds.mp hz)
  filter_upwards [ht,h.kick_small he hy hp ha' hn heq hd hS] with y hyt hsmall
  intro B hr hsm
  let W := stateChart k Y z y
  let H := poissonMetric (B y)
  let F := orbitField y.1 ε y.2.2 H
  have hw : ContDiff ℝ 2 W := by
    simpa only [deform,id_eq,add_sub_cancel_left] using (state_deform_c2 ha' hy z y).sub contDiff_id
  have hb : ∀ p ∈ closedRegion 2, regularMotion y.1 ε y.2.2 W H p = 0 := by
    intro p hmem
    change stateMotion k ε Y z B y p = 0
    rw [← hr.1 hmem]
    simp [vectorValue,diskValue]
  have ho : OrbitEquation W F := ⟨hw,fun x _ => stateChart_flip hm z y x,
    orbitField_deriv hw hb,hsm⟩
  have he' : EqOn W (vectorValue k (positionPart k y.2)) (closedRegion 2) :=
    turn_agree (V := fun q : ℝ × StateAt k => positionPart k q.2) (x := ((0:ℝ),z)) heq y
  have hbound : OrbitBound δ W F := by
    intro r t
    let c : CollarKey := (r,t)
    have hf : DifferentiableAt ℝ (F r.val) (orbitInput r.val W (arcLabel c)) := by
      have hq := (ho.smooth r t.val).self_of_nhds.differentiableAt (by simp)
      rw [show orbitInput r.val W (arcLabel c) = fullState W r.val t.val from orbitInput_eq hw _ _]
      exact hq.comp _ (differentiableAt_const r.val |>.prodMk differentiableAt_id)
    obtain ⟨hl,hd',he''⟩ := orbit_split hb hw
      (vector_finite k 1 (by norm_num; linarith) y.2.1.val.2)
      (vector_finite k 2 ha' _) he' (state_accel_value ha' hy heq y) (arc_label_mem c).1 hf
    rw [← orbitInput_eq hw]
    apply ctrl _ hyt _ (hsmall c).2 c _ hl he''
    rw [hd']
    exact (hsmall c).1
  obtain ⟨Z,hZ,hx⟩ := ext W F ho hbound
  apply extend_motion k ha y.2.1 hZ
  intro p hmem
  have hq : p ∈ closedRegion 2 := (Real.sqrt_le_iff.mp (show rad p ≤ 2 from hmem.2)).2
  exact (hx hmem).trans (congrArg (p + ·) (he' hq))

end Dust.Spectral.Spatial
