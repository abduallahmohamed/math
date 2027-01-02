import Ring.BranchCenter
import Ring.Inversion
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 280000

open Filter Topology
variable {s : ℝ}

open Dust.Finite
variable {r : ℝ} {hs : 3/2 < s-1} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {u : E → Motion hs} {δ : E → ℝ} {a : SourceArray hs r}
  {ε : ℝ} {t : E → ℝ} {W : E → XY → XY}

variable (hr : 1 ≤ r) (hu : LocalMotion hs r x u)
  (hd : ContDiffAt ℝ ∞ δ x) (h0 : δ x = 0)
  (he : ε ∈ Set.Ioc (0:ℝ) (1/24)) (hw : BaselineChart (W x))
  (ha : branchMetric hs r 0 a = sourceLimit ε (W x))
  (hm : TrialMatterPatch hs r x a u δ ε t W)
include hr hu hd h0 he hw ha hm

theorem field_residual :
    ∃ F : E × SourceArray hs r → SourceArray hs r, ContDiffAt ℝ ∞ F (x,a) ∧
      (∀ᶠ c in 𝓝 a, F (x,c) = c - a) ∧
      ∀ᶠ y in 𝓝 (x,a), F y = 0 →
        SourceLaw (δ y.1) ε (t y.1) (W y.1) (branchMetric hs r (u y.1) y.2) := by
  obtain ⟨A,hA,hB,hC⟩ := field_rhs hr hu hd h0 hm
  have hz : ∀ᶠ c in 𝓝 a, branchMetric hs r 0 (A (x,c)) = sourceLimit ε (W x) := by
    have ht : Tendsto (fun c => (x,c)) (𝓝 a) (𝓝 (x,a)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [ht.eventually hB] with c hc
    simpa only [hu.2.1,h0,einsteinSource_zero he hw] using hc
  have heq := ha.trans hz.self_of_nhds.symm
  let D := a - A (x,a)
  refine ⟨fun y => y.2 - (A y + D),contDiffAt_snd.sub (hA.add contDiffAt_const),?_,?_⟩
  · filter_upwards [hz] with c hc
    have h := hC (x,c) (x,a) (branch_amplitude (hc.trans hz.self_of_nhds.symm))
    rw [h]
    unfold D
    abel
  filter_upwards [hB] with y hy
  intro h
  unfold SourceLaw
  exact (congrArg (branchMetric hs r (u y.1)) (sub_eq_zero.mp h)).trans
    ((branch_center heq _ (A y)).trans hy)

theorem field_solution [CompleteSpace E] :
    ∃ φ : E → SourceArray hs r, φ x = a ∧ ContDiffAt ℝ ∞ φ x ∧
      ∀ᶠ y in 𝓝 x, SourceLaw (δ y) ε (t y) (W y) (branchMetric hs r (u y) (φ y)) := by
  obtain ⟨F,hF,hz,heq⟩ := field_residual hr hu hd h0 he hw ha hm
  obtain ⟨φ,hφ,hdφ,hsol,_⟩ := Inversion.field_branch hF hz
  refine ⟨φ,hφ,hdφ,?_⟩
  have ht : Tendsto (fun y => (y,φ y)) (𝓝 x) (𝓝 (x,a)) := by
    rw [← hφ]
    exact tendsto_id.prodMk_nhds hdφ.continuousAt
  filter_upwards [ht.eventually heq,hsol] with y hy hs'
  exact hy hs'

end Dust.Spectral.Spatial
