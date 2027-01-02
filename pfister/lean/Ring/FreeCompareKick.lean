import Ring.FreeCompare
import Ring.FreeBranchKick
import Ring.FreeBranch
import Ring.FreeSelect
import Ring.FreeLowerLaw

noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096

variable {s ε : ℝ} {hs : 3/2 < s-1}
    {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {x : E} {p : P} {W : E → XY → XY} {Z : P → XY → XY}
    {δ τ : E → ℝ} {v : E → Motion fourthOrder} {u : P → Motion hs}
    {ψ : E → SourceArray fourthOrder 8} {φ : P → SourceArray hs 8}
    {bb : 1 < (4:ℝ)-1} {Q : E → FreeArgs bb}
    {ba : 1 < s-1} {A : P → FreeArgs ba} {σ t : P → ℝ}

variable {k : 1 < s} {l : 1 < (4:ℝ)} {K : P → DiskVector k} {L : E → DiskVector l}

theorem FreeBranch.compatible_kick
    (low : FreeBranch fourthOrder 8 ε x W δ τ v ψ bb Q)
    (high : FreeBranch hs 8 ε p Z σ t u φ ba A)
    (he : ε ∈ Ioc (0:ℝ) (1/24))
    (hd : ContDiffAt ℝ ∞ δ x) (h0 : δ x = 0)
    (hl : ContDiffAt ℝ ∞ (fun y => Real.sqrt (τ y / ε)) x)
    (hq : ContDiffAt ℝ ∞ Q x)
    (ha : 5 ≤ s) (hbase : sourceLimit ε (Z p) = sourceLimit ε (W x))
    (hZ : ∀ᶠ y in 𝓝 p, EqOn (Z y) (freePosition ba (A y)) (closedRegion 2))
    (hW : ∀ᶠ y in 𝓝 x, EqOn (W y) (freePosition bb (Q y)) (closedRegion 2))
    (hK : ∀ᶠ y in 𝓝 p, EqOn (vectorValue k (K y)) (independentKick (σ y) ε (t y) (Z y)
      (freeVelocity ba (A y)) (physicalBranch hs 8 (u y) (φ y))) (closedRegion 2))
    (hL : ∀ᶠ y in 𝓝 x, EqOn (vectorValue l (L y)) (independentKick (δ y) ε (τ y) (W y)
      (freeVelocity bb (Q y)) (physicalBranch fourthOrder 8 (v y) (ψ y))) (closedRegion 2)) :
    ∀ᶠ y in 𝓝 (p,x), σ y.1 = δ y.2 → t y.1 = τ y.2 →
      freeLower ba bb (by linarith) (A y.1) = Q y.2 →
      L y.2 = lowerVector k l (by linarith) (K y.1) := by
  have tf : Tendsto Prod.fst (𝓝 (p,x)) (𝓝 p) := continuousAt_fst
  have ts : Tendsto Prod.snd (𝓝 (p,x)) (𝓝 x) := continuousAt_snd
  filter_upwards [low.compatible high he hd h0 hl hq ha hbase hZ hW,
    tf.eventually hZ,ts.eventually hW,tf.eventually hK,ts.eventually hL] with y hy hz hw hk hv
  intro hδ ht hq'
  have hb := hy hδ ht hq'
  rw [← hq'] at hw hv
  apply vectorValue_ext
  intro a ha'
  have hpos : Z y.1 a = W y.2 a :=
    (hz ha').trans ((lowerVector_value k l (by linarith) (diskArgs ba (A y.1).1).1 ha').symm.trans
      (hw ha').symm)
  have hvel : freeVelocity bb (freeLower ba bb (by linarith) (A y.1)) a =
      freeVelocity ba (A y.1) a := lowerVector_value k l (by linarith) (A y.1).2 ha'
  rw [lowerVector_value k l (by linarith) (K y.1) ha',hk ha',hv ha']
  simp only [independentKick,physicalBranch,hb,hδ,ht,hvel,radiusAt,atMeridian,deform,hpos]

end Dust.Spectral.Spatial
