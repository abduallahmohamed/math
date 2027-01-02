import Ring.WeakProduct

noncomputable section
open MeasureTheory Real Filter Topology
namespace Dust.Finite

def radialWeight (ε : ℝ) (p : XY) := 1+ε*p.1

variable {F G φ : XY → ℝ} {ε : ℝ}

lemma radius_smooth (ε : ℝ) : ContDiff ℝ 1 (radialWeight ε) := by
  unfold radialWeight
  fun_prop

lemma radius_gradient (F G : XY → ℝ) (ε : ℝ) (p : XY) :
    gradientPair F G (radialWeight ε) p = F p * ε := by
  have hd : HasFDerivAt (radialWeight ε) (ε • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    exact (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).const_smul ε).const_add 1
  simp [gradientPair, hd.fderiv]

lemma weight_positive (he : 0 ≤ ε) (he' : ε ≤ 1/24) {p : XY} (hp : p ∈ closedRegion 4) :
    1/2 ≤ radialWeight ε p := by
  change p.1^2+p.2^2 ≤ 4^2 at hp
  have h1 : -4 ≤ p.1 := by nlinarith [sq_nonneg p.2]
  unfold radialWeight
  nlinarith

lemma quotient_test (he : 0 ≤ ε) (he' : ε ≤ 1/24)
    (hf : ContDiff ℝ 1 φ) (hz : ∀ p, 4^2 ≤ p.1^2+p.2^2 → φ p = 0) :
    ContDiff ℝ 1 (φ / radialWeight ε) ∧
    (∀ p, 4^2 ≤ p.1^2+p.2^2 → (φ / radialWeight ε) p = 0) ∧
    (φ / radialWeight ε) * radialWeight ε = φ := by
  have hv : ∀ p, 4^2 ≤ p.1^2+p.2^2 → (φ / radialWeight ε) p = 0 := by
    intro p hp
    simp [hz p hp]
  have hn (p : XY) (hp : p ∈ closedRegion 4) : radialWeight ε p ≠ 0 :=
    (lt_of_lt_of_le (by norm_num) (weight_positive he he' hp)).ne'
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,hv,?_⟩
  · intro p
    by_cases hp : p ∈ closedRegion 4
    · exact hf.contDiffAt.div (radius_smooth ε).contDiffAt (hn p hp)
    have hc : Continuous (fun q : XY => q.1^2+q.2^2) := by fun_prop
    have hv' : φ / radialWeight ε =ᶠ[𝓝 p] (fun _ => (0:ℝ)) :=
      (hc.continuousAt.eventually (lt_mem_nhds (lt_of_not_ge hp))).mono fun q hq => hv q hq.le
    exact contDiffAt_const.congr_of_eventuallyEq hv'
  · ext p
    by_cases hp : p ∈ closedRegion 4
    · exact div_mul_cancel₀ _ (hn p hp)
    simp [hz p (lt_of_not_ge hp).le]

def drift (ε : ℝ) (F φ : XY → ℝ) :=
  ∫ p, (φ p / radialWeight ε p) * (F p * ε)

theorem equations.unweight {J : (XY → ℝ) → ℝ}
    (hw : equations 4 ε F G J) (he : 0 ≤ ε) (he' : ε ≤ 1/24) :
    WeakPair 4 F G (fun φ => J (φ / radialWeight ε) + drift ε F φ) := by
  intro φ hf hz
  obtain ⟨hc,h0,heq⟩ := quotient_test he he' hf hz
  have hh := integral_gradientPair_product hw.1 hw.2.1 hc (radius_smooth ε) h0
  rw [heq] at hh
  dsimp only; rw [hh, ← hw.2.2.1 _ hc h0, add_comm _ (drift ε F φ)]
  congr 1
  · simp only [drift,Pi.div_apply,radius_gradient]
  · apply integral_congr_ae
    filter_upwards with p
    simp only [gradientPair, liftRadius, radialWeight]
    ring

end Dust.Finite
#print axioms Dust.Finite.equations.unweight
