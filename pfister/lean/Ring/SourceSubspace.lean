import Ring.BranchRhs
import Ring.UniformTrial

noncomputable section
open Dust.Finite
namespace Dust.Spectral.Spatial
variable {s : ℝ}

def SourceSymmetry (B : Metric) : Prop :=
  (∀ x i j, B x i j = B x j i) ∧ AxialMetric B

theorem sourceLimit_symmetry (ε : ℝ) (W : XY → XY) : SourceSymmetry (sourceLimit ε W) :=
  ⟨fun x i j => by simp [sourceLimit,eq_comm], sourceLimit_axial ε W⟩

theorem SourceSymmetry.add {A B : Metric} (ha : SourceSymmetry A) (hb : SourceSymmetry B) :
    SourceSymmetry (A + B) := by
  have hp (x : Space) (v w : Dust.Vec) :
      pairing ((A+B) x) v w = pairing (A x) v w + pairing (B x) v w := by
    simp only [Pi.add_apply, pairing, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  constructor
  · intro x i j
    exact congrArg₂ (· + ·) (ha.1 x i j) (hb.1 x i j)
  intro θ x v w
  rw [hp,hp,ha.2 θ x v w,hb.2 θ x v w]

theorem SourceSymmetry.smul {B : Metric} (hb : SourceSymmetry B) (c : ℝ) :
    SourceSymmetry (c • B) := by
  have hp (x : Space) (v w : Dust.Vec) :
      pairing ((c • B) x) v w = c * pairing (B x) v w := by
    simp only [Pi.smul_apply, pairing, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
  constructor
  · intro x i j
    exact congrArg (c * ·) (hb.1 x i j)
  intro θ x v w
  rw [hp,hp,hb.2 θ x v w]

variable {hs : 3/2 < s-1} {r : ℝ}

theorem branchMetric_add (u : Motion hs) (a b : SourceArray hs r) :
    branchMetric hs r u (a + b) = branchMetric hs r u a + branchMetric hs r u b := by
  funext x
  apply Matrix.ext
  intro i j
  simp [branchMetric,movingDensity,mul_add]

theorem branchMetric_smul (u : Motion hs) (c : ℝ) (b : SourceArray hs r) :
    branchMetric hs r u (c • b) = c • branchMetric hs r u b := by
  funext x
  apply Matrix.ext
  intro i j
  simp only [branchMetric,movingDensity,Pi.smul_apply,Matrix.smul_apply,map_smul,
    smul_apply,smul_eq_mul]
  exact mul_left_comm _ _ _

def symmetrySpace (hs : 3/2 < s-1) (r : ℝ) : Submodule ℝ (SourceArray hs r) where
  carrier := {b | SourceSymmetry (branchMetric hs r 0 b)}
  zero_mem' := by
    change SourceSymmetry (branchMetric hs r 0 0)
    simp [SourceSymmetry,AxialMetric,pairing,branchMetric,movingDensity]
  add_mem' := by
    intro a b ha hb
    change SourceSymmetry (branchMetric hs r 0 (a + b))
    rw [branchMetric_add]
    exact SourceSymmetry.add ha hb
  smul_mem' := by
    intro c b hb
    change SourceSymmetry (branchMetric hs r 0 (c • b))
    rw [branchMetric_smul]
    exact SourceSymmetry.smul hb c

theorem branchMetric_continuous_entry (hs : 3/2 < s-1) (r : ℝ) (u : Motion hs)
    (x : Space) (i j : Index) : Continuous (fun b => branchMetric hs r u b x i j) := by
  let p := Function.invFun (movedPoint (canonicalChart hs) u) x
  have he : Continuous (fun b : SourceArray hs r => b i j) :=
    (continuous_apply j).comp (continuous_apply i)
  exact continuous_const.mul ((BoundedContinuousFunction.evalCLM ℝ p (β := ℝ)).continuous.comp
    ((amplitude hs r).continuous.comp he))

theorem symmetrySpace_closed (hs : 3/2 < s-1) (r : ℝ) :
    IsClosed (symmetrySpace hs r : Set (SourceArray hs r)) := by
  have hc := branchMetric_continuous_entry hs r 0
  have hp (x : Space) (v w : Dust.Vec) :
      Continuous (fun b => pairing (branchMetric hs r 0 b x) v w) := by
    unfold pairing
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((hc x i j).mul continuous_const).mul continuous_const
  change IsClosed {b | SourceSymmetry (branchMetric hs r 0 b)}
  simp only [SourceSymmetry,AxialMetric,Set.ofPred_and,Set.ofPred_forall]
  exact (isClosed_iInter fun x => isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_eq (hc x i j) (hc x j i)).inter
    (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_eq (hp _ _ _) (hp _ _ _))

instance symmetrySpace_complete (hs : 3/2 < s-1) (r : ℝ) :
    CompleteSpace (symmetrySpace hs r) :=
  @IsClosed.completeSpace_coe _ _ _ _ (symmetrySpace_closed hs r)

end Dust.Spectral.Spatial
