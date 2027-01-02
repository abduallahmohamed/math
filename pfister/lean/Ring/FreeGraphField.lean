import Ring.FreeModel
import Ring.SelectField

noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096

variable {s ε : ℝ} {hs : 3/2 < s-1} {bb : 1 < s-1} {k : 1 < s}
  {Y : XY → XY} {z : StateAt k} {W : FreeState bb → XY → XY}
  {v : FreeState bb → Motion hs} {φ : FreeState bb → SourceArray hs 8}
  {K : FreeState bb → DiskVector k} {u : ℝ × StateAt k → Motion hs}
  {ψ : ℝ × StateAt k → SourceArray hs 8}

/-- On the motion graph the independent labels recover the original law.
Both models transport the source by the same map, so local field uniqueness
applies even if their source representatives differ. -/
theorem FreeModel.graph_field (m : FreeModel hs bb ε Y z W v φ K)
    (low : SolvedTube hs 8 ε ((0:ℝ),z) (stateChart k Y z) Prod.fst (fun y => y.2.2) u ψ)
    (he : ε ∈ Ioc (0:ℝ) (1/24)) (hp : 0 < z.2) (hs' : 1 < s-2) (hn : ∃ n : ℕ, s = n) :
    ∀ᶠ y in 𝓝 ((0:ℝ),z), branchMetric hs 8 (v (freeState bb y)) (φ (freeState bb y)) =
      branchMetric hs 8 (u y) (ψ y) := by
  let x := ((0:ℝ),z)
  let T := freeState bb
  have ht : Tendsto T (𝓝 x) (𝓝 (T x)) := (freeState_smooth bb).continuous.tendsto _
  have hy : BaselineChart Y := m.origin ▸ m.branch.baseline
  have hl : ContDiffAt ℝ ∞ (fun y : ℝ × StateAt k => y.2.2) x := contDiffAt_snd.snd
  have hsel := select_field le_rfl he contDiffAt_fst rfl
    ((hl.div_const ε).sqrt (div_pos hp he.1).ne') hn low.baseline low.motion low.labels
    low.geometry low.smooth.continuousAt low.limit low.law
  have hbase : branchMetric hs 8 0 (φ (T x)) = branchMetric hs 8 (u x) (ψ x) := by
    have h := m.branch.limit
    rw [m.graph] at h
    rw [show u x = 0 from low.motion.2.1]
    exact h.trans low.limit.symm
  have hpair : Tendsto (fun y => (y,φ (T y))) (𝓝 x) (𝓝 (x,φ (T x))) :=
    tendsto_id.prodMk_nhds (m.branch.smooth.continuousAt.tendsto.comp ht)
  filter_upwards [hpair.eventually (hsel _ hbase),ht.eventually m.branch.labels,
    low.labels,ht.eventually m.branch.law] with y huniq hv hu hfree
  have heq : movedPoint (canonicalChart hs) (v (T y)) = movedPoint (canonicalChart hs) (u y) := by
    funext p
    exact (hv.2.2 p).trans (by rw [m.graph,m.graph,← hu.2.2 p])
  have hb : branchMetric hs 8 (v (T y)) (φ (T y)) = branchMetric hs 8 (u y) (φ (T y)) := by
    funext p i j
    unfold branchMetric movingDensity
    rw [heq]
  have hc : ChartOK (stateChart k Y z y) := ⟨hu.1,hu.2.1⟩
  have ha := m.agree (freeState bb y)
  rw [m.graph] at ha
  have hd : ContDiff ℝ 1 (deform (stateChart k Y z y)) := turn_c1 hs' hy _ _ y
  have hq := graphInput_trace bb hs' y.2.1 hd ha
  change FreeLaw bb y.1 ε y.2.2 (W (freeState bb y)) (graphInput bb y.2.1)
    (branchMetric hs 8 (v (T y)) (φ (T y))) at hfree
  rw [m.graph,hb] at hfree
  refine hb.trans (huniq ?_)
  exact (free_law_iff he hc hc (fun _ _ => rfl) hq ha (by norm_num [rad]) _ _ _).mp hfree

end Dust.Spectral.Spatial
