import Ring.CollarField
import Ring.LapSmooth
noncomputable section
open Dust.Finite Dust.Clock Set Filter Topology
open scoped ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

theorem NewtonBalance.collar {e t : ℝ} {u : XY → XY} (hb : NewtonBalance e u t)
    (he : e ∈ Ioc (0:ℝ) (1/24)) (hu : ContDiff ℝ 2 u)
    {r : ℝ} (hr : r ∈ Ioc (3/2:ℝ) 2) :
    ContDiff ℝ ∞ (fun θ => deform u (turnXY θ (r,0))) := by
  obtain ⟨k,hc⟩ := hb.1
  have hm (θ : ℝ) := turned_mem (show r ∈ Ioc (0:ℝ) 2 from
    ⟨by linarith [hr.1],hr.2⟩) θ
  apply second_orbit (contDiff_id.add hu) r (collarAccel e t r u)
  · intro θ
    have h := hb.everywhere he hu _ (hm θ)
    have hp : speedSq (turnXY θ (r,0)) = speedSq (r,0) := by
      rw [speedSq,rad_turnXY]; rfl
    rw [hp] at h
    have ha := eq_sub_of_add_eq h
    exact (inv_smul_smul₀ (clock_positive (r,0)).ne' _).symm.trans
      (congrArg (fun v : XY => (speedSq (r,0))⁻¹ • v) ha)
  intro θ
  apply collarAccel_smooth hc he (hm θ)
  rw [rad_turnXY]
  simpa [rad,Real.sqrt_sq (show 0 ≤ r by linarith [hr.1])] using hr.1

theorem point_branch :
    let h : 1 < ((6:ℕ):ℝ) := by norm_num
    let b : 1 < ((6:ℕ):ℝ)-1 := by norm_num
    ∀ U ∈ 𝓝 (0 : motionGraph h × ℝ), ∀ᶠ e in 𝓝[>] (0:ℝ),
      ∃ he : e ∈ Ioc (0:ℝ) (1/24), ∃ z ∈ U,
        let u := vectorValue h (positionPart h z)
        RegularRoot (n:=3) b (by norm_num) ⟨e,he⟩ z ∧
        PointBalance e u z.2 ∧ ContDiff ℝ 4 (deform u) ∧
        ContDiffOn ℝ 4 (turnAccel (deform u)) (closedRegion 2) ∧
        ContDiffOn ℝ 4 (ringField e u) (closedRegion 2) ∧
        ∀ r ∈ Ioc (3/2:ℝ) 2, ContDiff ℝ ∞ (fun θ => deform u (turnXY θ (r,0))) := by
  intro h b U hU
  have ha : 1 < ((6:ℕ):ℝ)-2 := by norm_num
  have hn : ((6:ℕ):ℝ) ≤ 2*((3:ℕ):ℝ) := by norm_num
  filter_upwards [three_orders U hU] with e he
  obtain ⟨hi,z,hz,hw,_⟩ := he
  obtain ⟨hx,ht,hg⟩ := RegularRoot.regularity ha hn ⟨e,hi⟩ 4 (by norm_num) z hw
  refine ⟨hi,z,hz,hw,RegularRoot.point ha hn ⟨e,hi⟩ z hw,hx,ht,hg,?_⟩
  exact fun _ hr => hw.2.1.collar hi (vector_finite h 2 (by norm_num) _) hr

/-- A witness stated solely with maps, physical equations and inequalities.
No graph or auxiliary cutoff appears in its assumptions or conclusion. -/
theorem positive_newtonian :
    ∃ (e t : ℝ) (u : XY → XY), 0 < e ∧ e < 1/24 ∧ 0 < t ∧
      NewtonBalance e u t ∧ PointBalance e u t ∧
      ContDiff ℝ 4 (deform u) ∧ ContDiffOn ℝ 4 (ringField e u) (closedRegion 2) ∧
      ∀ r ∈ Ioc (3/2:ℝ) 2, ContDiff ℝ ∞ (fun θ => deform u (turnXY θ (r,0))) := by
  obtain ⟨e,hs,he⟩ := ((point_branch univ univ_mem).and
    (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1/24)) :
      ∀ᶠ e in 𝓝[>] (0:ℝ), e < 1/24)).exists
  obtain ⟨hi,z,_,hw,hp,hx,_,hg,hl⟩ := hs
  exact ⟨e,z.2,_,hi.1,he,hw.2.2.1,hw.2.1,hp,hx,hg,hl⟩

end Dust.Spectral
