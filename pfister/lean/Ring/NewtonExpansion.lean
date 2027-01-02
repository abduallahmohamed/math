import Ring.NewtonDerivative
import Ring.BranchCertificate
noncomputable section
open MeasureTheory Filter Topology Set
namespace Dust.Spectral
set_option maxHeartbeats 800000
variable {n : ℕ} {K b : Space → ℝ} {C : ℝ}

open Real Dust.Finite

def poissonMetric (B : Dust.Metric) : Dust.Metric :=
  fun x i j => -rawPotential (fun y => B y i j) x / (4*π)

def DecaySource (C : ℝ) (B : Dust.Metric) : Prop :=
  ∀ i j, Continuous (fun y => B y i j) ∧ ∀ y, |B y i j| ≤ C * massWeight y

theorem poisson_partial {B : Dust.Metric} (hc : 0 ≤ C) (hb : DecaySource C B)
    (i j : Index) (hs : Differentiable ℝ (fun x => poissonMetric B x i j))
    (k : Fin 3) (x : Space) :
    partialD k.succ (fun y => poissonMetric B y i j) x =
      (∫ y, fluxKernel k (x-y) * B y i j) / (4*π) := by
  have h := rawPotential_line hc (hb i j).1 (hb i j).2 x k
  unfold HasLineDerivAt at h
  have he := h.neg.div_const (4*π)
  rw [neg_neg] at he
  exact ((hs x).hasFDerivAt.hasLineDerivAt (axisStep k)).unique he

theorem poisson_expansion {B : Dust.Metric} (hc : 0 ≤ C) (hb : DecaySource C B)
    (hs : ∀ i j, Differentiable ℝ (fun x => poissonMetric B x i j)) :
    FarExpansion (poissonMetric B) B := by
  intro i j
  obtain ⟨hm,hw⟩ := hb i j
  constructor
  · apply ((grav_limit hc hm.measurable hw).neg.div_const (4*π)).congr'
    filter_upwards with x
    unfold poissonMetric rawPotential
    ring
  intro k
  have ht := (newton_flux_limit hc hm.measurable hw k).div_const (4*π)
  rw [zero_div] at ht
  apply ht.congr'
  filter_upwards with x
  rw [poisson_partial hc hb i j (hs i j)]
  unfold farCoeff
  ring

theorem poisson_certificate {ε : ℝ} {W : XY → XY} (he : ε ∈ Ioc (0:ℝ) (1/24))
    (hw : BaselineChart W) {B : ℝ → Dust.Metric} {Y : ℝ → XY → XY} {s : ℝ → ℝ}
    (hc : 0 ≤ C)
    (hl : ∀ i : Fin 3, ∀ x, Tendsto (fun d => B d x i.succ i.succ)
      (𝓝[>] (0:ℝ)) (𝓝 (sourceLimit ε W x i.succ i.succ)))
    (hb : ∀ᶠ d in 𝓝[>] (0:ℝ), DecaySource C (B d))
    (hs : ∃ᶠ d in 𝓝[>] (0:ℝ),
      let U := poissonMetric (B d)
      TrialData d ε (s d) (Y d) U ∧ MotionLaw d ε (s d) (Y d) U ∧
      ReducedLaw (candidate d ε (s d) (Y d) U) ∧
      (candidate d ε (s d) (Y d) U).contracted = 0) :
    StationaryDustTorus := by
  refine branch_certificate (Y:=Y) (s:=s) (U:=fun d => poissonMetric (B d)) (C:=C)
    he hw hl (hb.mono fun _ h i => h i.succ i.succ) ?_
  apply (hs.and_eventually hb).mono
  rintro d ⟨⟨ht,hm,hr,hz⟩,hd⟩
  exact ⟨ht,hm,hr,hz,poisson_expansion hc hd fun i j =>
    (ht.smooth i j).differentiable (by simp)⟩

end Dust.Spectral
