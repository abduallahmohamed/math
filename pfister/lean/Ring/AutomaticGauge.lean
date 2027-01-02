import Ring.InputSmall
import Ring.InputEval
import Ring.InputTube
noncomputable section
open Dust.Finite Filter Topology Set
namespace Dust.Spectral
set_option maxHeartbeats 1200000
variable {δ ε t C : ℝ} {W : XY → XY} {U B : Metric}

theorem TrialData.input_bounds (d : TrialData δ ε t W U)
    (h : ∀ x, weightedInput (candidate δ ε t W U) x ∈ admissibleInputs) :
    GaugeBounds (candidate δ ε t W U) := by
  constructor
  · intro x
    have hr : 1 ≤ gaugeRadius x := by
      unfold gaugeRadius
      exact Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg ‖x‖])
    rw [← inputCoeff_eq d x]
    exact (h x).2 _ ⟨inv_nonneg.mpr (by linarith),inv_le_one_of_one_le₀ hr⟩
  refine ⟨2,fun x => ?_⟩
  have he := (h x).1
  rw [inputCovector_eq d x,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),
    gaugeRadius,Real.sq_sqrt (by positivity)] at he
  rw [le_div_iff₀ (by positivity)]
  have hh : (1 + ‖x‖)^2 ≤ 2 * (1 + ‖x‖^2) := by nlinarith [sq_nonneg (1-‖x‖)]
  apply (mul_le_mul_of_nonneg_left hh (norm_nonneg _)).trans
  linarith only [he]

theorem automatic_gauge (hc : 0 ≤ C) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ e s Y B,
      let U := poissonMetric B
      DecaySource C B → TrialData d e s Y U → MotionLaw d e s Y U →
        SourceLaw d e s Y B → (candidate d e s Y U).contracted = 0 := by
  filter_upwards [input_small hc input_neighborhood] with d hd
  intro e s Y A V hb ht hm hr
  exact ht.gauge_zero hm ((ht.reduced_iff_source hc hb).mpr hr)
    (ht.input_bounds (hd e s Y A hb ht))

theorem coupled_certificate (he : ε ∈ Ioc (0:ℝ) (1/24)) (hw : BaselineChart W)
    {B : ℝ → Metric} {Y : ℝ → XY → XY} {s : ℝ → ℝ} (hc : 0 ≤ C)
    (hl : ∀ i : Fin 3, ∀ x, Tendsto (fun d => B d x i.succ i.succ)
      (𝓝[>] (0:ℝ)) (𝓝 (sourceLimit ε W x i.succ i.succ)))
    (hb : ∀ᶠ d in 𝓝[>] (0:ℝ), DecaySource C (B d))
    (hs : ∃ᶠ d in 𝓝[>] (0:ℝ),
      SourceRegular (s d) (Y d) (B d) ∧ MotionLaw d ε (s d) (Y d) (poissonMetric (B d)) ∧
      SourceLaw d ε (s d) (Y d) (B d)) :
    StationaryDustTorus := by
  refine regular_certificate (Y:=Y) (s:=s) he hw hc hl hb ?_
  apply (hs.and_eventually (hb.and ((uniform_trial hc).and (automatic_gauge hc)))).mono
  rintro d ⟨⟨hr,hm,hf⟩,hd,ht,hg⟩
  exact ⟨hr,hm,hf,hg ε _ _ _ hd (ht ε he _ _ _ hd hr) hm hf⟩

end Dust.Spectral
