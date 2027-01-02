import Ring.TraceDense
import Ring.TraceWindow
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 350000

open Filter Topology
variable {s : ℝ}

open Dust.Finite Dust.Clock
variable {r ε : ℝ} {hs : 3/2 < s} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {Y : XY → XY} {f : E → Space → ℝ}

def TubeRep (hs : 3/2 < s) (x : E) (ε : ℝ) (Y : XY → XY) (f : E → Space → ℝ) : Prop :=
  ∃ A : E → Coeff, ContDiffAt ℝ ∞ A x ∧ ∀ᶠ y in 𝓝 x, ∀ p : Domain,
    rad (tubeLabel ε Y p.ofLp) ≤ 2 → sobolevEmbed hs (A y) p = (f y p.ofLp : ℂ)

theorem TubeRep.mul_cut (h : TubeRep hs x ε Y f) {g : Space → ℝ}
    (hd : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    TubeRep hs x ε Y (fun y p => g p * f y p) := by
  obtain ⟨T,hT⟩ := cut_mul_exists hs hd hc
  obtain ⟨A,ha,hA⟩ := h
  refine ⟨fun y => T (A y),T.contDiff.contDiffAt.comp x ha,?_⟩
  filter_upwards [hA] with y hy
  intro p hp
  rw [hT,hy p hp,Complex.ofReal_mul]

theorem tube_rep_sum {F : Index → E → Space → ℝ}
    (h : ∀ i, TubeRep hs x ε Y (F i)) :
    TubeRep hs x ε Y (fun y p => ∑ i, F i y p) := by
  unfold TubeRep at h
  choose A ha hA using h
  refine ⟨fun y => ∑ i, A i y,ContDiffAt.sum (fun i _ => ha i),?_⟩
  filter_upwards [eventually_all.mpr hA] with y hy
  intro p hp
  rw [map_sum,sum_apply,Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => hy i p hp

theorem compact_patch_order {A : E → Coeff} (hr : 1 ≤ r)
    (ha : ContDiffAt ℝ ∞ A x)
    (he : ∀ᶠ y in 𝓝 x, (∀ p : Domain, sobolevEmbed hs (A y) p = (f y p.ofLp : ℂ)) ∧
      ∀ p, r ≤ radial p → f y p = 0) : LocalPatch hs 4 r x f := by
  obtain ⟨t,ht⟩ : ∃ t : ℝ, s = t-1 := ⟨s+1,by ring⟩
  subst s
  exact compact_patch hr ha he

theorem TubeRep.label (h : TubeRep hs x ε Y f) (hr : 4 ≤ r)
    (he : ε ∈ Set.Ioc (0:ℝ) (1/24)) (hy : BaselineChart Y)
    {g : E → XY → ℝ} (hg : ∀ᶠ y in 𝓝 x, ∀ p, rad (tubeLabel ε Y p) ≤ 2 →
      f y p = g y (tubeLabel ε Y p)) : LabelPatch hs r x ε Y g := by
  obtain ⟨χ,hχ⟩ := trace_window
  obtain ⟨T,hT⟩ := cut_mul_exists hs χ.smooth χ.compact
  obtain ⟨A,ha,hA⟩ := h
  let F := fun y p => χ.val p * scalar hs (A y) p
  have hh : LocalPatch hs 4 r x F := by
    let B := T.comp realCoeff
    have hd : ContDiffAt ℝ ∞ (fun y => B (A y)) x := B.contDiff.contDiffAt.comp x ha
    refine compact_patch_order (hs := hs) (r := r) (A := fun y => B (A y)) (f := F)
      (by linarith : 1 ≤ r) hd ?_
    filter_upwards with y
    constructor
    · intro p
      simp only [B,ContinuousLinearMap.comp_apply,hT,realCoeff_apply]
      exact (Complex.ofReal_mul _ _).symm
    intro p hp
    have hz : χ.val p = 0 := χ.zero (fun h' => h'.2.not_ge (hr.trans hp))
    simp [F,hz]
  refine ⟨F,hh.forget_weight (by linarith),?_⟩
  filter_upwards [hA,hg] with y h1 h2
  intro p hp
  obtain ⟨h3,h4⟩ := tube_window_bounds he hy p hp
  unfold F scalar
  rw [hχ p h3 h4,one_mul,h1 (WithLp.toLp 2 p) hp,Complex.ofReal_re]
  exact h2 p hp

end Dust.Spectral.Spatial
