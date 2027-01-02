import Ring.WeakShape
import Ring.PlaneTurn
import Mathlib.Analysis.InnerProductSpace.Dual

noncomputable section
open MeasureTheory TemperedDistribution FourierTransform
open scoped InnerProductSpace
namespace Dust.Spectral
variable {s : ℝ}
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

/-- Rephase the Fourier representative to move a point evaluation without
increasing the coefficient norm. -/
lemma eval_translate (h : 1 < s) (p q : Plane) (x : Coeff) :
    ∃ y : Coeff, ‖y‖ ≤ ‖x‖ ∧ sobolevEmbed h y q = sobolevEmbed h x p := by
  obtain ⟨a,ha,hx,_⟩ := embed_witness h x
  let χ (v u : Plane) : ℂ := Real.fourierChar ⟪u, v⟫_ℝ
  have hχ (v : Plane) : Continuous (χ v) :=
    (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)).subtypeVal
  let m := fun u => χ p u / χ q u
  have hm : Continuous m := (hχ p).div (hχ q) (fun _ => Circle.coe_ne_zero _)
  have hm1 (u : Plane) : ‖m u‖ = 1 := by simp [m,χ]
  let b := fun u => m u * a u
  have hb : Integrable b := ha.bdd_mul hm.aestronglyMeasurable (.of_forall fun u => (hm1 u).le)
  let g := fun u => m u * (𝓕 x : Coeff) u
  have hg : MemLp g 2 volume :=
    (Lp.memLp (𝓕 x : Coeff)).of_le
      (hm.aestronglyMeasurable.mul (Lp.memLp (𝓕 x : Coeff)).aestronglyMeasurable)
      (.of_forall fun u => by simp [g,hm1])
  let y : Coeff := 𝓕⁻ (hg.toLp _)
  have hy : (𝓕 y : Coeff) =ᵐ[volume] g := by
    rw [show 𝓕 y = hg.toLp g from fourier_fourierInv_eq _]
    exact hg.coeFn_toLp
  refine ⟨y,?_,?_⟩
  · rw [← Lp.norm_fourier_eq y, ← Lp.norm_fourier_eq x]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hy] with u hu
    simp [hu,g,hm1]
  have ht : 𝓕 (represent s y) = freqField hb := by
    apply (represent_freq_iff s y hb).mpr
    filter_upwards [hy,(represent_freq_iff s x ha).mp hx] with u hu hv
    simp only [hu,g,hv,b,Complex.real_smul]
    ring
  rw [embed_of_frequency h _ hb ht,embed_of_frequency h _ ha hx,
    Real.fourierInv_eq,Real.fourierInv_eq]
  apply integral_congr_ae
  filter_upwards with u
  change χ q u * (m u * a u) = χ p u * a u
  rw [← mul_assoc,show χ q u * m u = χ p u from mul_div_cancel₀ _ (Circle.coe_ne_zero _)]

lemma realAt_norm (h : 1 < s) (p q : Plane) : ‖realAt h p‖ = ‖realAt h q‖ := by
  have hb (v w : Plane) : ‖realAt h v‖ ≤ ‖realAt h w‖ := by
    apply (realAt h v).opNorm_le_bound (norm_nonneg _)
    intro x
    obtain ⟨y,hy,he⟩ := eval_translate h v w x
    rw [show realAt h v x = realAt h w y from congrArg Complex.re he.symm]
    exact ((realAt h w).le_opNorm y).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
  exact le_antisymm (hb p q) (hb q p)

/-- Evaluation is continuous in operator norm, including at the lowest
orders strictly above the two-dimensional embedding threshold. -/
theorem continuous_realAt (h : 1 < s) : Continuous (realAt h) := by
  let U := InnerProductSpace.toDual ℝ Coeff
  let f := fun p => U.symm (realAt h p)
  have hn (p q : Plane) : ‖f p‖ = ‖f q‖ := by
    unfold f
    rw [U.symm.norm_map,U.symm.norm_map,realAt_norm h p q]
  have hc : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro q
    have hw : Continuous (fun p => ⟪f p,f q⟫_ℝ) := by
      simp only [f,U,InnerProductSpace.toDual_symm_apply]
      exact (sobolevEmbed h (U.symm (realAt h q))).continuous.re
    have hd : Continuous (fun p => ‖f p - f q‖) := by
      have he (p : Plane) : ‖f p - f q‖ =
          Real.sqrt (‖f q‖^2 - 2*⟪f p,f q⟫_ℝ + ‖f q‖^2) := by
        have he := norm_sub_sq_real (f p) (f q)
        rw [hn p q] at he
        rw [← he,Real.sqrt_sq (norm_nonneg _)]
      simp_rw [he]
      exact Real.continuous_sqrt.comp ((continuous_const.sub
        (continuous_const.mul hw)).add continuous_const)
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa using hd.continuousAt (x := q) |>.tendsto
  simpa only [Function.comp_def,f,U.apply_symm_apply] using U.continuous.comp hc

end Dust.Spectral
