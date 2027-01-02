import Ring.ShiftCut
import Ring.SpatialCutMul
import Ring.SpatialLocalRep

noncomputable section
open Filter Topology
open scoped ContDiff
namespace Dust.Spectral.Spatial
variable {r : ℝ} (χ : ShiftCut r)

private lemma cut_outside {x : Space} (hx : 2 < radial x) : x ∉ tsupport χ.val := by
  apply notMem_tsupport_iff_eventuallyEq.mpr
  filter_upwards [radial_cont.continuousAt.eventually (lt_mem_nhds hx)] with y hy
  exact χ.outer y hy.le

theorem cut_first_outer (i : Index) {x : Space} (hx : 2 < radial x) :
    partialD i χ.val x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h =>
    cut_outside χ hx (tsupport_fderiv_apply_subset ℝ (spacePart (basis i)) h)

theorem cut_second_outer (i j : Index) {x : Space} (hx : 2 < radial x) :
    partialD i (partialD j χ.val) x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h =>
    cut_outside χ hx (tsupport_fderiv_apply_subset ℝ (spacePart (basis j))
      (tsupport_fderiv_apply_subset ℝ (spacePart (basis i)) h))

private theorem cut_rep {f : Space → ℝ} (hf : ContDiff ℝ ∞ f)
    (hz : ∀ {x}, 2 < radial x → f x = 0) : ∃ a : Coeff, LocalRep 2 a f := by
  have hc : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Space) 2)
    intro x hx
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (space_norm_le_radial x).trans (le_of_not_gt fun h => hx (hz h))
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  have h : (3:ℝ)/2 < 2 := by norm_num
  obtain ⟨a,ha⟩ := smooth_coord h (Complex.ofRealCLM.contDiff.comp (hf.comp L.contDiff))
    ((hc.comp_homeomorph L.toHomeomorph).comp_left rfl)
  exact ⟨a,rep_embed h ha⟩

theorem cut_first_smooth (i : Index) : ContDiff ℝ ∞ (partialD i χ.val) :=
  (χ.hd.fderiv_right (by simp)).clm_apply contDiff_const

theorem cut_second_smooth (i j : Index) : ContDiff ℝ ∞ (partialD i (partialD j χ.val)) :=
  ((cut_first_smooth χ j).fderiv_right (by simp)).clm_apply contDiff_const

def cutFirst (i : Index) : Coeff :=
  (cut_rep (cut_first_smooth χ i) (cut_first_outer χ i)).choose

def cutSecond (i j : Index) : Coeff :=
  (cut_rep (cut_second_smooth χ i j) (cut_second_outer χ i j)).choose

theorem cut_first_rep (i : Index) : LocalRep 2 (cutFirst χ i) (partialD i χ.val) :=
  (cut_rep (cut_first_smooth χ i) (cut_first_outer χ i)).choose_spec

theorem cut_second_rep (i j : Index) :
    LocalRep 2 (cutSecond χ i j) (partialD i (partialD j χ.val)) :=
  (cut_rep (cut_second_smooth χ i j) (cut_second_outer χ i j)).choose_spec

end Dust.Spectral.Spatial
#print axioms Dust.Spectral.Spatial.cut_first_rep
#print axioms Dust.Spectral.Spatial.cut_second_rep
