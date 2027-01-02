import Ring.NearLabel
import Ring.TurnMotion
import Ring.NearCompactNewton
import Ring.TraceMetric
import Ring.TurnDirection
noncomputable section
open Dust.Finite Dust.Clock MeasureTheory Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 430000
variable {s ε : ℝ} {Y : XY → XY}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {h : 1 < s} {V : E → DiskVector h}

theorem near_turn_motion (hs : 3/2 < s) (hn : ∃ n : ℕ, s = n)
    (he : ε ∈ Ioc (0:ℝ) (1/24)) (hy : BaselineChart Y)
    (hv : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ V z) :
    ∃ A : E → Vec, (∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ A z) ∧ ∀ y i (p : Domain),
      sobolevEmbed hs (A y i) p =
        (variation ε (turnChart h Y x V y - Y) (revolve ε (undo Y) p.ofLp) i : ℂ) := by
  choose χ hχ using turn_direction he hy
  choose T hT using fun i => turn_lift hs hn he hy (χ i)
  let U := fun (y : E) (i : Fin 3) => if i = 2 then (V y - V x).2 else (V y - V x).1
  refine ⟨fun y i => T i (extendH h (U y i)),?_,?_⟩
  · filter_upwards [hv] with z hz
    apply contDiffAt_pi.mpr
    intro i
    have hd : ContDiffAt ℝ ∞ (fun y => U y i) z := by
      by_cases hi : i = 2
      · simp only [U,hi,↓reduceIte]
        exact (hz.sub contDiffAt_const).snd
      simp only [U,hi,↓reduceIte]
      exact (hz.sub contDiffAt_const).fst
    exact ((T i).comp (extendH h)).contDiff.contDiffAt.comp z hd
  intro y i p
  have ho (a : XY) (ha : 3 < rad a) : (turnChart h Y x V y - Y) a = 0 := by
    rw [Pi.sub_apply,turn_outer Y x V hy y a ha,hy.outside a ha,sub_zero]
  rw [hT i,hχ i _ ho]
  simp only [Pi.sub_apply,turnChart,add_sub_cancel_left,Prod.smul_snd,Prod.smul_fst,
    smul_eq_mul,Pi.mul_apply,vectorValue]
  by_cases hi : i = 2 <;> simp only [U,hi,↓reduceIte] <;> rfl

variable {r : ℝ} {hs : 3/2 < s-1} {u : E → Motion hs} {W : E → XY → XY}
  {b : E → SourceArray hs r}

theorem near_trace_metric (hr : 4 ≤ r) (he : ε ∈ Set.Ioc (0:ℝ) (1/24))
    (hy : BaselineChart (W x)) (hu : LocalMotion hs r x u) (hw : TubeLabels hs x u ε W)
    (hdu : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ u z)
    (hb : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ b z) (ht : MeridianTrace hs ε (W x)) (i j : Index) :
    NearLabelPatch hs r x ε (W x) (fun y a =>
      onRing ε (W y) (physicalBranch hs r (u y) (b y)) a i j) := by
  obtain ⟨T,hT⟩ := ht
  obtain ⟨χ,hχ,_⟩ := ball_cut (by norm_num : (0:ℝ) < 4)
  obtain ⟨A,ha,hA⟩ := near_compact_newton hs χ
  let B := fun y => (u y,(b y i j).val.1)
  have hB : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ B z := by
    filter_upwards [hdu,hb] with z hz hb'
    have hf : ContDiff ℝ ∞ (forgetShells hs r) := by unfold forgetShells; fun_prop
    exact hf.contDiffAt.comp (f := fun y => (u y,b y i j)) z
      (hz.prodMk (contDiffAt_pi.mp (contDiffAt_pi.mp hb' i) j))
  have hd : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ A (B z) := by
    apply hB.self_of_nhds.continuousAt.eventually
    unfold B
    rw [hu.2.1]
    exact ha _
  let D := fun y => T (A (B y))
  let F := fun y => scalar hs (D y)
  refine ⟨F,?_,?_⟩
  · filter_upwards [hB,hd] with z hz hdz
    apply LocalPatch.forget_weight (q := 4) _ (by linarith)
    apply compact_patch (A := D) (by linarith) (T.contDiff.contDiffAt.comp z (hdz.comp z hz))
    filter_upwards with y
    refine ⟨fun p => Complex.ext rfl (hT _ p).1,?_⟩
    intro p hp
    unfold F scalar D
    rw [(hT _ (WithLp.toLp 2 p)).2.1 (hr.trans hp)]
    rfl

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

#print axioms Dust.Spectral.Spatial.near_turn_motion
#print axioms Dust.Spectral.Spatial.near_trace_metric
