import Ring.FreeRhs
import Ring.FieldUnique
import Ring.FieldInvariant
import Ring.FieldResidual
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 800000

open Filter Topology
variable {s : ℝ}

open Dust.Finite
variable {r : ℝ} {hs : 3/2 < s-1} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {u : E → Motion hs} {δ : E → ℝ} {a : SourceArray hs r}
  {ε : ℝ} {t : E → ℝ} {W : E → XY → XY}

variable {d : ℝ} {bb : 1 < d-1} {Q : E → FreeArgs bb}
variable (hr : 1 ≤ r) (hu : LocalMotion hs r x u)
  (hd : ContDiffAt ℝ ∞ δ x) (h0 : δ x = 0)
  (hbase : ∀ H, freeSource bb 0 ε (t x) (W x) (Q x) H = sourceLimit ε (W x))
  (ha : branchMetric hs r 0 a = sourceLimit ε (W x))
  (hm : FreeTrialPatch hs r x a u δ ε t W bb Q)
include hr hu hd h0 hbase ha hm

theorem free_field_unique_invariant [CompleteSpace E] :
    ∃ φ : E → SourceArray hs r, φ x = a ∧ ContDiffAt ℝ ∞ φ x ∧
      (∀ᶠ y in 𝓝 (x,a), FreeLaw bb (δ y.1) ε (t y.1) (W y.1) (Q y.1)
          (branchMetric hs r (u y.1) y.2) ↔
        branchMetric hs r (u y.1) y.2 = branchMetric hs r (u y.1) (φ y.1)) ∧
      ∀ (P : Metric → Prop) (M : Submodule ℝ (SourceArray hs r)), IsClosed (M : Set (SourceArray hs r)) →
        (∀ᶠ y in 𝓝 (x,a), y.2 - a ∈ M ↔ P (branchMetric hs r (u y.1) y.2)) →
        (∀ᶠ y in 𝓝 (x,a), P (branchMetric hs r (u y.1) y.2) →
          P (freeSource bb (δ y.1) ε (t y.1) (W y.1) (Q y.1) (physicalBranch hs r (u y.1) y.2))) →
        ∀ᶠ q in 𝓝 x, P (branchMetric hs r (u q) (φ q)) := by
  obtain ⟨A,hA,hB,hC⟩ := free_field_rhs hr hu hd h0 hm
  have hz : ∀ᶠ c in 𝓝 a, branchMetric hs r 0 (A (x,c)) = sourceLimit ε (W x) := by
    have ht : Tendsto (fun c => (x,c)) (𝓝 a) (𝓝 (x,a)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [ht.eventually hB] with c hc
    simpa only [hu.2.1,h0,hbase] using hc
  have heq := ha.trans hz.self_of_nhds.symm
  let D := a - A (x,a)
  let K := fun y => A y + D
  let F := fun y : E × SourceArray hs r => y.2 - K y
  have hF : ContDiffAt ℝ ∞ F (x,a) := contDiffAt_snd.sub (hA.add contDiffAt_const)
  have hslice : ∀ᶠ c in 𝓝 a, F (x,c) = c - a := by
    filter_upwards [hz] with c hc
    have h := hC (x,c) (x,a) (branch_amplitude (hc.trans hz.self_of_nhds.symm))
    change c - (A (x,c) + (a - A (x,a))) = c - a
    rw [h]
    abel
  obtain ⟨φ,hφ,hdφ,hsol,huniq⟩ := Inversion.field_branch hF hslice
  let G := fun y : E × SourceArray hs r => (y.1,K y)
  have hG : Tendsto G (𝓝 (x,a)) (𝓝 (x,a)) := by
    have hk : K (x,a) = a := by unfold K D; abel
    have hg : ContinuousAt G (x,a) :=
      continuousAt_fst.prodMk (hA.continuousAt.add continuousAt_const)
    simpa only [ContinuousAt,show G (x,a) = (x,a) by simp [G,hk]] using hg
  have ht : Tendsto (fun y => (y,φ y)) (𝓝 x) (𝓝 (x,a)) := by
    rw [← hφ]
    exact tendsto_id.prodMk_nhds hdφ.continuousAt
  refine ⟨φ,hφ,hdφ,?_,?_⟩
  case refine_2 =>
    intro P M hc hM hpres
    have hinv : ∀ᶠ y in 𝓝 (x,a), y.2 - a ∈ M → F y ∈ M := by
      filter_upwards [hM,hG.eventually hM,hpres,hB] with y hy hg hpr hb
      intro hin
      have hout : K y - a ∈ M := by
        apply hg.mpr
        change P (branchMetric hs r (u y.1) (A y + (a - A (x,a))))
        rw [branch_center heq,hb]
        exact hpr (hy.mp hin)
      have hsub := M.sub_mem hin hout
      rw [sub_sub_sub_cancel_right] at hsub
      exact hsub
    filter_upwards [ht.eventually hM,ht.eventually (field_invariant hF hslice M hc hinv),hsol]
      with q hq hi hzero
    exact hq.mp (hi hzero)
  have hp : Tendsto Prod.fst (𝓝 (x,a)) (𝓝 x) := continuousAt_fst
  have hv : Tendsto u (𝓝 x) (𝓝 0) := hu.2.1 ▸ hu.1.continuousAt.tendsto
  filter_upwards [hB,hG.eventually hB,hG.eventually huniq,hp.eventually (ht.eventually hB),
    hp.eventually hsol,(hv.comp hp).eventually (movingDensity_apply (canonicalChart hs))]
    with y hy hg hq hb hroot hmoving
  have hk := (branch_center heq (u y.1) (A y)).trans hy
  change branchMetric hs r (u y.1) (K y) = _ at hk
  constructor
  · intro h
    have he' := h.trans hk.symm
    have hsame : branchMetric hs r (u y.1) (A (G y)) = branchMetric hs r (u y.1) (A y) := by
      refine hg.trans ?_
      change freeSource bb (δ y.1) ε (t y.1) (W y.1) (Q y.1)
        (poissonMetric (branchMetric hs r (u y.1) (K y))) = _
      rw [← he']
      exact hy.symm
    have heA : A (G y) = A y := by
      apply hC
      intro i j
      apply BoundedContinuousFunction.ext
      intro p
      have hval := congrArg (fun B : Metric => B (movedPoint (canonicalChart hs) (u y.1) p) i j) hsame
      change ∀ b : spatialAmp, ∀ q, movingDensity (canonicalChart hs) (u y.1) b
        (movedPoint (canonicalChart hs) (u y.1) q) = massWeight q * b q at hmoving
      simp only [branchMetric,hmoving] at hval
      have hpos : 0 < massWeight p := by have := radius_nn p; unfold massWeight; positivity
      exact mul_left_cancel₀ hpos.ne' hval
    have hfix : F (G y) = 0 := by
      change A y + D - (A (G y) + D) = 0
      rw [heA,sub_self]
    have hφ' : φ y.1 = K y := hq.mp hfix
    rw [hφ']
    exact he'
  · intro h
    rw [h]
    have hk' : φ y.1 = K (y.1,φ y.1) := sub_eq_zero.mp hroot
    exact (congrArg (branchMetric hs r (u y.1)) hk').trans
      ((branch_center heq _ _).trans hb)

theorem free_field_unique [CompleteSpace E] :
    ∃ φ : E → SourceArray hs r, φ x = a ∧ ContDiffAt ℝ ∞ φ x ∧
      ∀ᶠ y in 𝓝 (x,a), FreeLaw bb (δ y.1) ε (t y.1) (W y.1) (Q y.1)
          (branchMetric hs r (u y.1) y.2) ↔
        branchMetric hs r (u y.1) y.2 = branchMetric hs r (u y.1) (φ y.1) := by
  obtain ⟨φ,hφ,hc,h,_⟩ := free_field_unique_invariant hr hu hd h0 hbase ha hm
  exact ⟨φ,hφ,hc,h⟩


end Dust.Spectral.Spatial
