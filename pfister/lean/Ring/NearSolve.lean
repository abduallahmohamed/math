import Ring.NearWeightedKernel
import Ring.SpatialHessian
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 1400000

open Filter Topology Dust.Bootstrap
variable {s : ℝ} {n : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem near_forceLift_smooth (hs : 3/2 < s-1) (hn : s ≤ 2*n) (v : Vec) (b : Coeff) :
    ∀ᶠ z in 𝓝 ((0,v,b) : Vec × Vec × Coeff), ContDiffAt ℝ ∞ (forceLift hs hn) z := by
  let F := fun z : Vec × Vec × Coeff =>
    (correction hs z.1,z.2.1,(pushSource hs z.1 z.2.2,(0 : Mat)))
  have hc : ContDiff ℝ ∞ F := by
    have := correction_smooth hs
    have ht := (source_smooth hs).comp
      (show ContDiff ℝ ∞ (fun z : Vec × Vec × Coeff => (z.1,z.2.2)) by fun_prop)
    exact ((correction_smooth hs).comp contDiff_fst).prodMk
      ((contDiff_fst.comp contDiff_snd).prodMk (ht.prodMk contDiff_const))
  have ht : Tendsto (fun z => (F z).1) (𝓝 (0,v,b)) (𝓝 0) := by
    simpa only [F,correction_zero] using hc.fst.continuous.tendsto (0,v,b)
  filter_upwards [ht.eventually (drift_small hs n)] with z hz
  have hh : ContDiffAt ℝ ∞ (spatialSolve hs hn) (F z) := by
    unfold spatialSolve recoverField
    apply solve_contDiffAt
    · fun_prop
    · fun_prop
    · exact hz.1
  exact hh.comp z hc.contDiffAt

theorem near_undoRow_smooth (hs : 3/2 < s-1) (j : Fin 3) (x : Coeff) :
    ∀ᶠ z in 𝓝 ((0,x) : Vec × Coeff), ContDiffAt ℝ ∞ (undoRow hs j) z := by
  have := correction_smooth hs
  have := jacOp_smooth hs
  have h : ∀ᶠ u in 𝓝 (0 : Vec), ‖jacOp hs u‖ < 1 :=
    (isOpen_lt (jacOp_smooth hs).continuous.norm continuous_const).mem_nhds (by simp [jacOp_zero])
  have ht : Tendsto Prod.fst (𝓝 (0,x)) (𝓝 (0:Vec)) := continuousAt_fst
  filter_upwards [ht.eventually h] with z hz
  unfold undoRow
  apply solve_contDiffAt
  · fun_prop
  · simp only [Fin.sum_univ_three]
    fun_prop
  · exact hz

theorem near_forceCoords_smooth (L : SpaceChange E) (b : spatialAmp) :
    ∀ᶠ z in 𝓝 (0,b), ContDiffAt ℝ ∞ (forceCoords L) z := by
  simp only [contDiffAt_pi,eventually_all]
  intro i
  filter_upwards [near_movingGradient_smooth L i b] with z hz
  exact toCoeff.contDiff.contDiffAt.comp z (unweightTwo.contDiff.contDiffAt.comp z hz)

theorem near_forceHs_smooth (hs : 3/2 < s-1) (L : SpaceChange E) (q : E →L[ℝ] Vec)
    (b : spatialAmp) (x : Coeff) :
    ∀ᶠ z in 𝓝 (0,b,x), ContDiffAt ℝ ∞ (forceHs hs L q) z := by
  let K := fun p : E × spatialAmp × Coeff => (q p.1,forceCoords L (p.1,p.2.1),p.2.2)
  let R := fun p : E × spatialAmp × Coeff => (p.1,p.2.1)
  have hr : ContDiff ℝ ∞ R := by unfold R; fun_prop
  have hk : ∀ᶠ z in 𝓝 (0,b,x), ContDiffAt ℝ ∞ K z := by
    filter_upwards [(hr.continuous.tendsto (0,b,x)).eventually (near_forceCoords_smooth L b)] with z hz
    exact (q.contDiff.contDiffAt.comp z contDiffAt_fst).prodMk
      ((hz.comp z hr.contDiffAt).prodMk (contDiffAt_snd.comp z contDiffAt_snd))
  have ht : ∀ᶠ z in 𝓝 (K (0,b,x)), ContDiffAt ℝ ∞ (forceLift hs (ceiling_bound hs)) z := by
    simp only [K,map_zero]
    exact near_forceLift_smooth hs _ _ _
  filter_upwards [hk,hk.self_of_nhds.continuousAt.eventually ht] with z hz htz
  exact htz.comp z hz

theorem near_gradientSolve_smooth (hs : 3/2 < s-1) (b : sourceSpace hs) :
    ∀ᶠ z in 𝓝 (0,b), ContDiffAt ℝ ∞ (gradientSolve hs) z := by
  let T := (ContinuousLinearMap.id ℝ (Motion hs)).prodMap (sourceSpace hs).subtypeL
  have ht : ContDiff ℝ ∞ T := by fun_prop
  have hv := near_forceHs_smooth hs (canonicalChart hs) (Motion hs).subtypeL b.val.1 b.val.2
  filter_upwards [(ht.continuous.tendsto (0,b)).eventually hv] with z hz
  exact hz.comp z ht.contDiffAt

theorem near_hessianSolve_smooth (hs : 3/2 < s-1) (b : sourceSpace hs) :
    ∀ᶠ z in 𝓝 (0,b), ContDiffAt ℝ ∞ (hessianSolve hs) z := by
  simp only [contDiffAt_pi,eventually_all]
  intro i j
  let K := fun z : Motion hs × sourceSpace hs =>
    ((Motion hs).subtypeL z.1,gradientSolve hs z i)
  have hk : ∀ᶠ z in 𝓝 (0,b), ContDiffAt ℝ ∞ K z := by
    filter_upwards [near_gradientSolve_smooth hs b] with z hz
    exact ((Motion hs).subtypeL.contDiff.contDiffAt.comp z contDiffAt_fst).prodMk
      (contDiffAt_pi.mp hz i)
  have ht := near_undoRow_smooth hs j (gradientSolve hs (0,b) i)
  filter_upwards [hk,hk.self_of_nhds.continuousAt.eventually ht] with z hz htz
  exact htz.comp z hz

end Dust.Spectral.Spatial
