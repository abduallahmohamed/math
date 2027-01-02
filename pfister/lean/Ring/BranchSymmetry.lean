import Ring.SourcePreservation
import Ring.BranchTwice
import Ring.FieldUnique
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 280000

open Filter Topology
variable {s : ℝ}

open Dust.Finite
variable {r ε : ℝ} {hs : 3/2 < s-1} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {u : E → Motion hs} {W : E → XY → XY} {δ t : E → ℝ} {a : SourceArray hs r}

theorem branch_decay_local (hs : 3/2 < s-1) (r : ℝ) :
    ∀ᶠ v in 𝓝 (0 : Motion hs), ∀ b : SourceArray hs r,
      ∃ C, 0 ≤ C ∧ DecaySource C (branchMetric hs r v b) := by
  filter_upwards [moving_decay (canonicalChart hs)] with v hv
  intro b
  have h (i j : Index) := hv (amplitude hs r (b i j))
  choose C hC hc using fun i j => (h i j).2
  have hn (i : Index) : 0 ≤ ∑ j, C i j := Finset.sum_nonneg fun j _ => hC i j
  refine ⟨∑ i, ∑ j, C i j, Finset.sum_nonneg fun i _ => hn i,fun i j => ⟨(h i j).1,?_⟩⟩
  intro p
  exact (hc i j p).trans (mul_le_mul_of_nonneg_right
    ((Finset.single_le_sum (f := C i) (fun k _ => hC i k) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun l => ∑ k, C l k) (fun l _ => hn l) (Finset.mem_univ i)))
    (massWeight_nn p))

theorem physical_symmetry (hs : 3/2 < s-1) (r : ℝ) :
    ∀ᶠ v in 𝓝 (0 : Motion hs), ∀ b : SourceArray hs r,
      SourceSymmetry (branchMetric hs r v b) → SourceSymmetry (physicalBranch hs r v b) := by
  filter_upwards [branch_decay_local hs r] with v hv
  intro b h
  obtain ⟨C,hc,hB⟩ := hv b
  exact ⟨poisson_symmetric h.1,poisson_axial hc hB h.2⟩

theorem field_symmetry [CompleteSpace E]
    (hr : 1 ≤ r) (hu : LocalMotion hs r x u) (hw : TubeLabels hs x u ε W)
    (hd : ContDiffAt ℝ ∞ δ x) (h0 : δ x = 0)
    (he : ε ∈ Set.Ioc (0:ℝ) (1/24)) (hy : BaselineChart (W x))
    (ha : branchMetric hs r 0 a = sourceLimit ε (W x))
    (hm : TrialMatterPatch hs r x a u δ ε t W) :
    ∀ᶠ y in 𝓝 (x,a), SourceLaw (δ y.1) ε (t y.1) (W y.1)
        (branchMetric hs r (u y.1) y.2) → SourceSymmetry (branchMetric hs r (u y.1) y.2) := by
  obtain ⟨φ,_,_,heq,hinv⟩ := field_unique_invariant hr hu hd h0 he hy ha hm
  have hp : Tendsto Prod.fst (𝓝 (x,a)) (𝓝 x) := continuousAt_fst
  have hv : Tendsto (u ∘ Prod.fst) (𝓝 (x,a)) (𝓝 0) :=
    (show Tendsto u (𝓝 x) (𝓝 0) from hu.2.1 ▸ hu.1.continuousAt.tendsto).comp hp
  have hφ : ∀ᶠ q in 𝓝 x, SourceSymmetry (branchMetric hs r (u q) (φ q)) := by
    apply hinv _ _ (symmetrySpace_closed hs r)
    · have hbase : a ∈ symmetrySpace hs r := by
        change SourceSymmetry (branchMetric hs r 0 a)
        rw [ha]
        exact sourceLimit_symmetry _ _
      filter_upwards [hp.eventually (tube_pullback_symmetry hu hw)] with y h
      rw [h y.2]
      exact ⟨fun h' => by simpa using (symmetrySpace hs r).add_mem h' hbase,
        fun h' => (symmetrySpace hs r).sub_mem h' hbase⟩
    · filter_upwards [hv.eventually (branch_classical hs r),hv.eventually (physical_symmetry hs r)]
        with y hf hh
      intro h
      exact einstein_symmetry (hh y.2 h) (fun i j => (hf y.2 i j).1) _ _ _ _
  filter_upwards [heq,hp.eventually hφ] with y h k
  intro hy'
  rw [h.mp hy']
  exact k

end Dust.Spectral.Spatial
