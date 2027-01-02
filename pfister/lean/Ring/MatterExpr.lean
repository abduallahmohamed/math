import Ring.MatterDifference
import Ring.HExpr
import Ring.HMetricExpr

noncomputable section
open Filter Topology
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 900000

variable {r : ℝ} {χ : ShiftCut r} {p : Space} {H M : Metric}

private theorem matter_window_read (c : Coeff) (a b : HVal) (t : ℝ) (x : Space) :
    hRead x (hPure (t • (hMul (hPure c) (a - b)).2)) =
      (t : ℂ) * (hRead x (hPure c) * (hRead x a - hRead x b)) := by
  rw [map_smul,map_smul,Complex.real_smul,← map_sub,← hRead_mul]
  simp [hRead,hMul_apply,hPure]

theorem matter_model_of_expr (hχ : ∀ x, 1 ≤ radial x → χ.val x = 0)
    (hs : ∀ d : Slots, HExpr (MatterDomain χ p H)
      (fun z x => zoom p z.1.1 M (shiftPoint χ z.2.1 x) d.1 d.2) (M p d.1 d.2))
    (hb : ∀ d : Slots, HExpr (MatterDomain χ p H)
      (fun z x => zoom p z.1.1 M x d.1 d.2) (M p d.1 d.2)) :
    MatterModel χ p H M := by
  obtain ⟨c,hc,ho⟩ := inner_cut_coeff
  choose A ha using hs
  choose B hb' using hb
  let T : MatterInput → Changes := fun z d =>
    z.1.1^2 • (hMul (hPure c) (A d z - B d z)).2
  refine ⟨T,?_,?_,?_⟩
  · filter_upwards [eventually_all.mpr fun d => (ha d).2.1,
      eventually_all.mpr fun d => (hb' d).2.1] with z hA hB
    apply contDiffAt_pi.mpr
    intro d
    have hρ : ContDiffAt ℝ ∞ (fun y : MatterInput => y.1.1) z := contDiffAt_fst.fst
    exact (hρ.pow 2).smul (((hMul (hPure c)).contDiff.contDiffAt.comp z
      ((hA d).sub (hB d))).snd)
  · filter_upwards with u
    funext d
    simp [T]
  filter_upwards [eventually_all.mpr fun d => (ha d).2.2,
    eventually_all.mpr fun d => (hb' d).2.2] with z hA hB
  intro κ hk hi hm hu d
  apply rep_embed (by norm_num)
  intro q
  let x := q.ofLp
  change sobolevEmbed (s:=2) (by norm_num) (T z d) (WithLp.toLp 2 x) =
    (matterDiff χ p z.1.1 M z.2.1 x d : ℂ)
  rw [← hRead_pure]
  unfold T matterDiff
  rw [matter_window_read,Complex.ofReal_mul]
  by_cases hx : radial x ≤ 2
  · have hD : MatterDomain χ p H z x := ⟨hx,κ,hk,hi x hx,hm,hu⟩
    rw [hA d x hD,hB d x hD,Complex.ofReal_sub]
    rcases le_or_gt (radial x) 1 with h|h
    · rw [hc x h,one_mul]
    simp [shiftPoint,hχ x h.le]
  simp [ho x (le_of_not_ge hx),shiftPoint,hχ x (by linarith)]

end Dust.Spectral.Spatial
