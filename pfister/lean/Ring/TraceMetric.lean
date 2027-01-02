import Ring.LabelGeometry
import Ring.LabelPositive
import Ring.TubeMeridian
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 280000

open Filter Topology
variable {s : ℝ}

open Dust.Finite Dust.Clock
variable {r ε : ℝ} {hs : 3/2 < s-1} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {u : E → Motion hs} {W : E → XY → XY} {b : E → SourceArray hs r}

def MeridianTrace (hs : 3/2 < s-1) (ε : ℝ) (Y : XY → XY) : Prop :=
  ∃ T : Coeff →L[ℝ] Coeff, ∀ a (p : Domain),
    let z := tubeLabel ε Y p.ofLp
    (sobolevEmbed hs (T a) p).im = 0 ∧
    (4 ≤ radial p.ofLp → sobolevEmbed hs (T a) p = 0) ∧
    (rad z ≤ 2 → sobolevEmbed hs (T a) p =
      (scalar (by linarith only [hs] : 3/2 < s) a (atMeridian ε Y z) : ℂ))

theorem trace_metric (hr : 4 ≤ r) (he : ε ∈ Set.Ioc (0:ℝ) (1/24))
    (hy : BaselineChart (W x)) (hu : LocalMotion hs r x u) (hw : TubeLabels hs x u ε W)
    (hb : ContDiffAt ℝ ∞ b x) (ht : MeridianTrace hs ε (W x)) (i j : Index) :
    LabelPatch hs r x ε (W x) (fun y a =>
      onRing ε (W y) (physicalBranch hs r (u y) (b y)) a i j) := by
  obtain ⟨T,hT⟩ := ht
  obtain ⟨χ,hχ,_⟩ := ball_cut (by norm_num : (0:ℝ) < 4)
  obtain ⟨A,ha,hA⟩ := compact_newton hs χ
  let B := fun y => (u y,(b y i j).val.1)
  have hB : ContDiffAt ℝ ∞ B x := by
    have hf : ContDiff ℝ ∞ (forgetShells hs r) := by unfold forgetShells; fun_prop
    exact hf.contDiffAt.comp (f := fun y => (u y,b y i j)) x
      (hu.1.prodMk (contDiffAt_pi.mp (contDiffAt_pi.mp hb i) j))
  have hd : ContDiffAt ℝ ∞ A (B x) := by unfold B; rw [hu.2.1]; exact ha _
  let D := fun y => T (A (B y))
  let F := fun y => scalar hs (D y)
  have hf : LocalPatch hs 4 r x F := by
    apply compact_patch (A := D) (by linarith) (T.contDiff.contDiffAt.comp x (hd.comp x hB))
    filter_upwards with y
    refine ⟨fun p => Complex.ext rfl (hT _ p).1,?_⟩
    intro p hp
    unfold F scalar D
    rw [(hT _ (WithLp.toLp 2 p)).2.1 (hr.trans hp)]
    rfl

  refine ⟨F,hf.forget_weight (by linarith),?_⟩
  have hv : Tendsto u (𝓝 x) (𝓝 0) := hu.2.1 ▸ hu.1.continuousAt.tendsto
  filter_upwards [hv.eventually hA,tube_onRing (r := r) he hy hw] with y hy' h
  intro p hp
  let z := tubeLabel ε (W x) p
  let m := atMeridian ε (W x) z
  have hm : radial m ≤ 4 := by
    apply tube_label_bound he hy
    unfold tubeLabel m
    rw [meridian_label hy he (meridian_positive hy he (show rad z ≤ 3 by linarith [show rad z ≤ 2 from hp]))]
    exact hp
  rw [h _ hp]
  have heq := hy' (b y i j).val.1 (WithLp.toLp 2 m)
  simp only [hχ _ hm,one_mul] at heq
  change (sobolevEmbed hs (T (A (B y))) (WithLp.toLp 2 p)).re = _
  rw [(hT _ (WithLp.toLp 2 p)).2.2 hp,Complex.ofReal_re]
  exact congrArg Complex.re heq

end Dust.Spectral.Spatial
