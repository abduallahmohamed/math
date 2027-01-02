import Ring.HVal
import Mathlib.Analysis.Calculus.ImplicitContDiff

noncomputable section
open Filter Topology
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 700000

/-- The constant and Sobolev parts give a uniform bound at all spatial points. -/
theorem h_read_small {b : ℝ} (hb : 0 < b) :
    ∀ᶠ u in 𝓝 (0 : HVal), ∀ x, ‖hRead x u‖ < b := by
  let T := sobolevEmbed (s := 2) (by norm_num)
  have hc : Continuous (fun u : HVal => ‖u.1‖ + ‖T u.2‖) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds
    (show ‖(0:HVal).1‖ + ‖T (0:HVal).2‖ < b by simpa using hb))] with u hu
  intro x
  change ‖(u.1 : ℂ) + T u.2 (WithLp.toLp 2 x)‖ < _
  refine lt_of_le_of_lt ((norm_add_le _ _).trans ?_) hu
  rw [Complex.norm_real]
  exact add_le_add le_rfl ((T u.2).norm_coe_le_norm _)

private lemma positive_square_read {z : ℂ} {t : ℝ}
    (hz : 0 < z.re) (he : z^2 = (t : ℂ)) :
    0 < t ∧ z = (Real.sqrt t : ℂ) := by
  have hi := congrArg Complex.im he
  simp only [sq,Complex.mul_im,Complex.ofReal_im] at hi
  have h0 : z.im = 0 := by
    apply (mul_eq_zero.mp (show z.re * z.im = 0 by nlinarith)).resolve_left hz.ne'
  have ht := congrArg Complex.re he
  simp only [sq,Complex.mul_re,Complex.ofReal_re,h0,zero_mul,sub_zero] at ht
  rw [← sq] at ht
  rw [← ht,Real.sqrt_sq hz.le]
  exact ⟨sq_pos_of_pos hz,Complex.ext rfl h0⟩

private theorem root_correction {b : ℝ} (hb : 0 < b) :
    ∃ R : HVal → HVal, R 0 = 0 ∧
      ∀ᶠ A in 𝓝 (0:HVal), ContDiffAt ℝ ∞ R A ∧
        (2*b) • R A + hMul (R A) (R A) = A := by
  let F := fun z : HVal × HVal => z.2 + (2*b)⁻¹ • (hMul z.2 z.2 - z.1)
  have hs : ContDiff ℝ ∞ F := by unfold F; fun_prop
  have h : ContDiffAt ℝ ∞ F (0,0) := hs.contDiffAt
  have hz : F (0,0) = 0 := by simp [F]
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have H := (h.differentiableAt hn).hasFDerivAt.comp (0 : HVal)
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0:HVal) (0:HVal))
  have D : HasFDerivAt (F ∘ fun y => (0,y)) (ContinuousLinearMap.id ℝ HVal) 0 := by
    have d := hasFDerivAt_id (𝕜 := ℝ) (0:HVal)
    have hd := d.add (((hMul.hasFDerivAt.clm_apply d).sub_const (0:HVal)).const_smul (2*b)⁻¹)
    convert hd using 1
    · funext v; simp [F]
    · simp
  have inv : ((fderiv ℝ F (0,0)).comp
      (ContinuousLinearMap.inr ℝ HVal HVal)).IsInvertible :=
    ⟨ContinuousLinearEquiv.refl ℝ HVal,D.unique H⟩
  let R := h.implicitFunction hn inv
  have hr : R 0 = 0 := h.implicitFunction_apply_self hn inv
  have hd : ContDiffAt ℝ ∞ R 0 := h.contDiffAt_implicitFunction hn inv
  have he : ∀ᶠ A in 𝓝 (0:HVal), F (A,R A) = 0 := by
    simpa only [hz] using h.eventually_apply_implicitFunction hn inv
  have hc : ContinuousAt (fun z => (fderiv ℝ F z).comp
      (ContinuousLinearMap.inr ℝ HVal HVal)) (0,0) :=
    (h.continuousAt_fderiv hn).clm_comp continuousAt_const
  have ht : Tendsto R (𝓝 0) (𝓝 0) := by simpa only [hr] using hd.continuousAt.tendsto
  have hg : Tendsto (fun q => (q,R q)) (𝓝 0) (𝓝 (0,0)) := tendsto_id.prodMk_nhds ht
  refine ⟨R,hr,?_⟩
  filter_upwards [he.eventually_nhds, (hd.of_le (m := 1) (by simp)).eventually (by simp),
    hg.eventually (hc.eventually inv.eventually_nhds)] with q hq hqR hi
  constructor
  · have hqF : ContDiffAt ℝ ∞ F (q,R q) := hs.contDiffAt
    apply (hqF.contDiffAt_implicitFunction hn hi).congr_of_eventuallyEq
    have htq : Tendsto (fun y => (y,R y)) (𝓝 q) (𝓝 (q,R q)) :=
      tendsto_id.prodMk_nhds hqR.continuousAt.tendsto
    filter_upwards [htq.eventually (hqF.eventually_apply_eq_iff_implicitFunction hn hi),hq]
      with y hy hy0
    exact (hy.mp (hy0.trans hq.self_of_nhds.symm)).symm
  · have heq := congrArg (fun z : HVal => (2*b) • z) hq.self_of_nhds
    have hnz : 2*b ≠ 0 := by positivity
    simpa only [F,smul_add,smul_smul,mul_inv_cancel₀ hnz,one_smul,smul_zero,
      ← add_sub_assoc,sub_eq_zero] using heq

/-- A smooth local square root at a positive constant. The neighborhood is
uniform in space, and real inputs give the ordinary positive square root. -/
theorem h_sqrt_near {a : ℝ} (ha : 0 < a) :
    ∃ R : HVal → HVal, R (hConst a) = hConst (Real.sqrt a) ∧
      ∀ᶠ A in 𝓝 (hConst a), ContDiffAt ℝ ∞ R A ∧
        ∀ x : Space, 0 < (hRead x (R A)).re ∧ hRead x (R A) ^ 2 = hRead x A ∧
          ∀ t : ℝ, hRead x A = (t : ℂ) → 0 < t ∧ hRead x (R A) = (Real.sqrt t : ℂ) := by
  let b := Real.sqrt a
  have hb : 0 < b := Real.sqrt_pos.mpr ha
  obtain ⟨T,hT,ht⟩ := root_correction hb
  let G := fun A : HVal => A - hConst a
  have hg : ContDiff ℝ ∞ G := contDiff_id.sub contDiff_const
  have tg : Tendsto G (𝓝 (hConst a)) (𝓝 0) := by
    simpa [G] using hg.continuous.tendsto (hConst a)
  have tt : Tendsto T (𝓝 0) (𝓝 0) := by
    simpa only [hT] using ht.self_of_nhds.1.continuousAt.tendsto
  refine ⟨fun A => hConst b + T (G A),by simp [G,b,hT],?_⟩
  filter_upwards [tg.eventually ht,(tt.comp tg).eventually (h_read_small hb)] with A hA hu
  refine ⟨contDiffAt_const.add (hA.1.comp A hg.contDiffAt),?_⟩
  intro x
  have hp : 0 < (hRead x (hConst b + T (G A))).re := by
    have hsmall := (Complex.abs_re_le_norm _).trans_lt (hu x)
    rw [map_add,hRead_const,Complex.add_re,Complex.ofReal_re]
    rw [add_comm]
    exact neg_lt_iff_pos_add.mp (abs_lt.mp hsmall).1
  have hs : hRead x (hConst b + T (G A)) ^ 2 = hRead x A := by
    have he := congrArg (hRead x) hA.2
    change hRead x ((2*b) • T (G A) + hMul (T (G A)) (T (G A))) = hRead x (A - hConst a) at he
    rw [map_add,map_smul,hRead_mul,map_sub,hRead_const,Complex.real_smul,Complex.ofReal_mul,
      Complex.ofReal_ofNat] at he
    rw [map_add,hRead_const]
    have hb2 : (b:ℂ)^2 = (a:ℂ) := by exact_mod_cast Real.sq_sqrt ha.le
    linear_combination he + hb2
  exact ⟨hp,hs,fun _ h => positive_square_read hp (hs.trans h)⟩

end Dust.Spectral.Spatial
