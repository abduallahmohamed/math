import Ring.InteriorGain
import Ring.ShellAmp
import Ring.ShellScale
import Ring.ShellBump
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 1400000

open Filter Topology
variable {U : Set Space} {s r : ℝ} {hs : 3/2 < s}

def band := {x : Space | 1/2 ≤ radial x ∧ radial x ≤ 6}

theorem shell_cut : ∃ χ : Cut band, ∀ x, 3/4 ≤ radial x → radial x ≤ 5 → χ.val x = 1 := by
  obtain ⟨χ,hd,hc,hl,hm,hr⟩ := shell_bump
  refine ⟨⟨χ,hd,hc,?_⟩,hm⟩
  apply closure_minimal _ ((isClosed_le continuous_const radial_cont).inter
    (isClosed_le radial_cont continuous_const))
  intro x hx
  exact ⟨le_of_not_ge fun h => hx (hl x h),le_of_not_ge fun h => hx (hr x h)⟩

theorem shell_input (R : ℝ) (hR : 1 ≤ R) : ∃ T : Interior →L[ℝ] Interior,
    ‖T‖ ≤ 4 ∧ ∀ z : Interior,
      (∀ x ∈ band, (T z).1 x = (R/(1+radial (R • x)))^1 * z.1 (R • x)) ∧
      (∀ i x, x ∈ band → (T z).2.1 i x = (R/(1+radial (R • x)))^2 * z.2.1 i (R • x)) ∧
      (T z).2.2 = R⁻¹ • z.2.2 := by
  obtain ⟨A,ha,ea⟩ := shell_amp 1 R hR
  obtain ⟨B,hb,eb⟩ := shell_amp 2 R hR
  let G : (Fin 3 → spatialAmp) →L[ℝ] (Fin 3 → spatialAmp) :=
    ContinuousLinearMap.pi fun i => B.comp (.proj i)
  let C := R⁻¹ • ContinuousLinearMap.id ℝ Coeff
  let T := A.prodMap (G.prodMap C)
  refine ⟨T,ContinuousLinearMap.opNorm_le_bound _ (by norm_num) ?_,
    fun z => ⟨fun x hx => ea _ x hx.1,fun i x hx => eb _ x hx.1,rfl⟩⟩
  intro z
  have h0 : 0 ≤ R := by linarith
  have hz := norm_nonneg z
  have h1 := norm_fst_le z
  have h2 := norm_snd_le z
  have hg := (norm_fst_le z.2).trans h2
  have hc := (norm_snd_le z.2).trans h2
  change ‖(A z.1,G z.2.1,C z.2.2)‖ ≤ _
  rw [Prod.norm_def,Prod.norm_def,max_le_iff,max_le_iff]
  refine ⟨(A.le_of_opNorm_le ha z.1).trans ?_,(pi_norm_le_iff_of_nonneg (by positivity)).mpr
    (fun i => (B.le_of_opNorm_le hb (z.2.1 i)).trans ?_),?_⟩
  · nlinarith
  · nlinarith [(norm_le_pi_norm z.2.1 i).trans hg]
  · change ‖R⁻¹ • z.2.2‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr h0)]
    nlinarith [inv_le_one_of_one_le₀ hR,norm_nonneg z.2.2]

end Dust.Spectral.Spatial
