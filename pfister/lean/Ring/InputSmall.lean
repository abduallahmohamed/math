import Ring.GaugeInput

noncomputable section
open Dust.Finite Filter Topology
open scoped ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 1100000

lemma gaugeRadius_bound (x : Dust.Gauge.Space) :
    (gaugeRadius x)^2 ≤ (1 + radial x.ofLp)^2 := by
  rw [gaugeRadius,Real.sq_sqrt (by positivity),radial_euclidean,WithLp.toLp_ofLp]
  nlinarith [norm_nonneg x]

private structure Sample (C : ℝ) where
  d : ℝ
  ε : ℝ
  t : ℝ
  W : XY → XY
  B : Metric
  x : Dust.Gauge.Space
  decay : DecaySource C B
  trial : TrialData d ε t W (poissonMetric B)

variable {C : ℝ}

private def Sample.input (p : Sample C) : fluxCoeff :=
  weightedInput (candidate p.d p.ε p.t p.W (poissonMetric p.B)) p.x

private lemma Sample.metric_eq (p : Sample C) (y : Space) (i j : Index) :
    (candidate p.d p.ε p.t p.W (poissonMetric p.B)).g y i j =
      Dust.flat i j + p.d^2 * poissonMetric p.B y i j := by
  simp only [candidate,trialMetric,RelMotion.perturbed,RelMotion.flat_eq]

private lemma Sample.deriv_bound (p : Sample C) (hc : 0 ≤ C) (k i j : Index) :
    |p.input.2 k i j| ≤ p.d^2 * |poissonBound C 2| := by
  change |(gaugeRadius p.x)^2 *
    metricD (candidate p.d p.ε p.t p.W (poissonMetric p.B)).g k i j p.x.ofLp| ≤ _
  rw [metricD_scale p.metric_eq p.trial.smooth,mul_left_comm,abs_mul,
    abs_of_nonneg (sq_nonneg p.d)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg p.d)
  cases k using Fin.cases with
  | zero =>
    have hz : spacePart (basis 0) = 0 := by ext i; simp [spacePart,basis]
    simp [metricD,partialD,hz]
  | succ k =>
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_right (gaugeRadius_bound p.x) (abs_nonneg _)).trans
      ((poisson_gradient_weighted hc p.decay p.x.ofLp i j
        ((p.trial.smooth i j).differentiable (by simp)) k).trans (le_abs_self _))

private lemma matrix_limit {α : Type} {l : Filter α} {u : α → Tensor} {A : Tensor}
    (h : ∀ i j, Tendsto (fun p => u p i j) l (𝓝 (A i j))) : Tendsto u l (𝓝 A) := by
  change Tendsto (fun p i j => u p i j) l (𝓝 (fun i j => A i j))
  exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (h i)

theorem input_small (hc : 0 ≤ C) {s : Set fluxCoeff} (hs : s ∈ 𝓝 flatCoeff) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ ε t W B, DecaySource C B → TrialData d ε t W (poissonMetric B) →
      ∀ x, weightedInput (candidate d ε t W (poissonMetric B)) x ∈ s := by
  let l := comap (Sample.d (C:=C)) (𝓝[>] (0:ℝ))
  have hd : Tendsto (Sample.d (C:=C)) l (𝓝 0) :=
    tendsto_comap.mono_right nhdsWithin_le_nhds
  have hh (M : ℝ) : Tendsto (fun p : Sample C => p.d^2 * M) l (𝓝 0) := by
    simpa using (hd.pow 2).mul_const M
  have hg : Tendsto (fun p : Sample C => p.input.1) l (𝓝 Dust.flat) := by
    apply matrix_limit
    intro i j
    refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (hh (poissonBound C 1)) (fun _ => norm_nonneg _) ?_)
    intro p
    change ‖(candidate p.d p.ε p.t p.W (poissonMetric p.B)).g p.x.ofLp i j -
      Dust.flat i j‖ ≤ p.d^2 * poissonBound C 1
    rw [p.metric_eq,add_sub_cancel_left,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (poisson_uniform hc p.decay _ _ _) (sq_nonneg _)
  have hj : Tendsto (fun p : Sample C => p.input.2) l (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro k
    apply matrix_limit
    intro i j
    exact squeeze_zero_norm (fun p => by rw [Real.norm_eq_abs]; exact p.deriv_bound hc k i j)
      (hh |poissonBound C 2|)
  have he : ∀ᶠ p : Sample C in l, p.input ∈ s := (hg.prodMk_nhds hj).eventually hs
  filter_upwards [eventually_comap.mp he] with d h
  intro ε t W B hb ht x
  exact h ⟨d,ε,t,W,B,x,hb,ht⟩ rfl

end Dust.Spectral
