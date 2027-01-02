import Ring.HOperator

noncomputable section
open Filter Topology
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 460000
set_option synthInstance.maxSize 4096

private abbrev OpIn := ZoomData × Space × Changes

private lemma op_mul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → HVal} {x : E} (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun z => hMul (f z) (g z)) x :=
  (hMul.contDiff.contDiffAt.comp x hf).clm_apply hg

private lemma op_sum {f : Index → OpIn → HVal} {x : OpIn}
    (hf : ∀ i, ContDiffAt ℝ ∞ (f i) x) :
    ContDiffAt ℝ ∞ (fun z => ∑ i, f i z) x :=
  ContDiffAt.sum (fun i _ => hf i)

variable {r : ℝ} (χ : ShiftCut r)

private lemma op_shift :
    ∀ᶠ w in 𝓝 (0:Space),
      (∀ j l, ContDiffAt ℝ ∞ (fun v => hB χ v j l) w) ∧
      ∀ k j l, ContDiffAt ℝ ∞ (fun v => hBD χ v k j l) w := by
  have hs : ContDiff ℝ ∞ (hSlope χ) := by unfold hSlope; fun_prop
  have ht : Tendsto (hSlope χ) (𝓝 0) (𝓝 0) := by
    simpa [hSlope] using hs.continuous.tendsto 0
  filter_upwards [ht.eventually h_recip_near] with w hw
  have hr := hw.1.comp w hs.contDiffAt
  have hv (l : Index) : ContDiffAt ℝ ∞ (fun v => wSpatial v l) w := by
    cases l using Fin.cases with
    | zero => simp only [wSpatial_zero]; exact contDiffAt_const
    | succ i => simp only [wSpatial_succ]; fun_prop
  have hd (k : Index) : ContDiffAt ℝ ∞ (fun v => hSlopeD χ v k) w := by
    unfold hSlopeD
    fun_prop
  constructor
  · intro j l
    exact contDiffAt_const.sub ((hv l).smul (op_mul contDiffAt_const hr))
  · intro k j l
    exact ((hv l).smul (op_mul
      ((op_mul contDiffAt_const (contDiffAt_const.add hs.contDiffAt)).sub
        (op_mul contDiffAt_const (hd k))) (op_mul hr hr))).neg

private lemma op_arg : ContDiff ℝ ∞ (fun z : OpIn => hArg z.1 z.2.2) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  unfold hArg
  fun_prop

private lemma op_inverse :
    ∀ᶠ z : OpIn in 𝓝 0,
      ContDiffAt ℝ ∞ (fun y : OpIn => hInverse (hArg y.1 y.2.2)) z := by
  have ht : Tendsto (fun y : OpIn => hArg y.1 y.2.2) (𝓝 0) (𝓝 0) := by
    have hz : hArg 0 0 = 0 := by ext i j <;> simp [hArg]
    simpa only [Prod.fst_zero,Prod.snd_zero,hz] using op_arg.continuous.tendsto 0
  filter_upwards [ht.eventually hInverse_spec] with z hz
  exact hz.1.comp z op_arg.contDiffAt

private lemma op_grad (d i j : Index) :
    ContDiff ℝ ∞ (fun z : OpIn => hGrad z.1 z.2.2 d i j) := by
  unfold hGrad
  fun_prop

private lemma op_hess (d e i j : Index) :
    ContDiff ℝ ∞ (fun z : OpIn => hHess z.1 z.2.2 d e i j) := by
  unfold hHess
  fun_prop

private lemma op_rhs :
    ∀ᶠ z : OpIn in 𝓝 0, ∀ i j,
      ContDiffAt ℝ ∞ (fun y : OpIn => hRhs χ y.1 y.2.1 y.2.2 i j) z := by
  have hw : ContDiff ℝ ∞ (fun y : OpIn => y.2.1) := contDiff_snd.fst
  have ht : Tendsto (fun y : OpIn => y.2.1) (𝓝 0) (𝓝 0) := hw.continuous.tendsto 0
  filter_upwards [ht.eventually (op_shift χ),op_inverse] with z hB' hI
  have hb (j l : Index) : ContDiffAt ℝ ∞ (fun y : OpIn => hB χ y.2.1 j l) z :=
    (hB'.1 j l).comp z (g := fun v => hB χ v j l) (f := fun y : OpIn => y.2.1) hw.contDiffAt
  have hd (k j l : Index) : ContDiffAt ℝ ∞ (fun y : OpIn => hBD χ y.2.1 k j l) z :=
    (hB'.2 k j l).comp z (g := fun v => hBD χ v k j l) (f := fun y : OpIn => y.2.1) hw.contDiffAt
  have hf : ContDiffAt ℝ ∞ (fun y : OpIn => hFirst χ y.1 y.2.1 y.2.2) z :=
    contDiffAt_pi.mpr fun d => contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
      op_sum fun l => op_mul (hb d l) (op_grad l i j).contDiffAt
  have hs (d e i j : Index) :
      ContDiffAt ℝ ∞ (fun y : OpIn => hSecond χ y.1 y.2.1 y.2.2 d e i j) z :=
    op_sum fun k => op_mul (hb d k) (op_sum fun l =>
      (op_mul (hd k e l) (op_grad l i j).contDiffAt).add
        (op_mul (hb e l) (op_hess k l i j).contDiffAt))
  intro i j
  have h₁ : ContDiffAt ℝ ∞ (fun y : OpIn =>
      ∑ d, ∑ e, hMul (hConst (Dust.flat d e)) (hHess y.1 y.2.2 d e i j)) z :=
    op_sum fun d => op_sum fun e => op_mul contDiffAt_const (op_hess d e i j).contDiffAt
  have h₂ := op_sum fun d => op_sum fun e =>
    op_mul (contDiffAt_pi.mp (contDiffAt_pi.mp hI d) e) (hs d e i j)
  have h₃ := (hQuad_smooth i j).contDiffAt.comp z (hf.prodMk hI)
  have ha : ContDiffAt ℝ ∞ (fun y : OpIn => 2 * y.1.1.1^2) z := by fun_prop
  have hfrees := (h₁.sub h₂).add (ha.smul h₃)
  simp only [Function.comp_def] at hfrees
  simp only [hRhs]
  exact hfrees

private def op_project (z : OpIn) : OpIn := (z.1,0,0)

private lemma op_project_smooth : ContDiff ℝ ∞ op_project :=
  contDiff_fst.prodMk (contDiff_const (c := ((0:Space),(0:Changes))))

private lemma op_base :
    ∀ᶠ z : OpIn in 𝓝 0, ∀ i j,
      ContDiffAt ℝ ∞ (fun y : OpIn => hRhs χ y.1 0 0 i j) z := by
  have ht : Tendsto op_project (𝓝 0) (𝓝 0) := op_project_smooth.continuous.tendsto 0
  filter_upwards [ht.eventually (op_rhs χ)] with z h0
  intro i j
  have hh := (h0 i j).comp z op_project_smooth.contDiffAt
  simp only [Function.comp_def,op_project] at hh
  exact hh

private lemma op_diff (c : Coeff) {u v : OpIn → HVal} {z : OpIn}
    (hu : ContDiffAt ℝ ∞ u z) (hv : ContDiffAt ℝ ∞ v z) :
    ContDiffAt ℝ ∞ (fun y => (hMul (hPure c) (u y - v y)).2) z := by
  have h := op_mul (contDiffAt_const (c := hPure c)) (hu.sub hv)
  exact h.snd

private lemma op_slot (c : Coeff) (d : Slots) :
    ∀ᶠ z : OpIn in 𝓝 0, ContDiffAt ℝ ∞ (fun y : OpIn => hVacuum χ c y.1 y.2 d) z := by
  filter_upwards [op_rhs χ,op_base χ] with z hz h0
  simp only [hVacuum]
  exact op_diff c (hz d.1 d.2) (h0 d.1 d.2)

/-- Smoothness of the localized vacuum equation in both data and unknowns near zero. -/
theorem h_op_smooth (c : Coeff) :
    ∀ᶠ z in 𝓝 ((0:ZoomData),(0:Space × Changes)),
      ContDiffAt ℝ ∞ (Function.uncurry (hVacuum χ c)) z := by
  change ∀ᶠ z : OpIn in 𝓝 0, ContDiffAt ℝ ∞ (Function.uncurry (hVacuum χ c)) z
  filter_upwards [eventually_all.mpr (op_slot χ c)] with z hz
  exact contDiffAt_pi.mpr hz

end Dust.Spectral.Spatial
