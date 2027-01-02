import Ring.HOperator

noncomputable section
open Filter Topology
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 1800000

theorem h_rhs_read {r : ℝ} (χ : ShiftCut r) :
    ∀ᶠ z in 𝓝 ((0 : ZoomData), (0 : Space × Changes)),
      ∀ (κ : Space → ℝ) (x : Space) (δ : ℝ) (H V : Metric) (p : Space) (ρ : ℝ),
      Continuous κ → κ x = 1 → z.1.1 = frozenData δ H p →
      (∀ d, MatchesZoom κ p ρ (slotsOf H d) (z.1.2 d)) →
      (∀ d, ContDiff ℝ 4 (slotsOf H d)) →
      (∀ d, LocalRep 4 (z.2.2 d) (slotsOf V d)) →
      (∀ d, ContDiff ℝ 2 (slotsOf V d)) →
      ∀ i j, hRead x (hRhs χ z.1 z.2.1 z.2.2 i j) =
        (shiftRhs χ z.2.1 δ (zoom p ρ H + V) 0 x i j : ℂ) := by
  let A := fun z : ZoomData × Space × Changes => hArg z.1 z.2.2
  have hA : Continuous A := by unfold A hArg; fun_prop
  have ht : Tendsto A (𝓝 0) (𝓝 0) := by
    have he : A 0 = 0 := by funext i j; simp [A,hArg]
    simpa only [he] using hA.tendsto 0
  have hw : Tendsto (fun z : ZoomData × Space × Changes => z.2.1) (𝓝 0) (𝓝 0) :=
    continuous_snd.fst.continuousAt
  filter_upwards [ht.eventually hInverse_spec,hw.eventually (h_shift_read χ)] with z hi hs
  intro κ x δ H V p ρ hk hx ha hm hh hu hv
  let G := zoom p ρ H + V
  have hG (i j : Index) : ContDiff ℝ 2 (fun y => G y i j) := by
    have hf : ContDiff ℝ 2 (slotsOf (zoom p ρ H) (i,j)) :=
      ((hh (i,j)).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)).comp
        (g := slotsOf H (i,j)) (f := fun y : Space => p + ρ • y) (by fun_prop)
    exact hf.add (hv (i,j))
  have h := h_base_read (a := z.1) (u := z.2.2) hk hx ha hm hh hu hv
  have hg (d i j : Index) : hRead x (hGrad z.1 z.2.2 d i j) =
      (partialD d (fun y => G y i j) x : ℂ) := (h i j).2.1 d
  have hess (d e i j : Index) : hRead x (hHess z.1 z.2.2 d e i j) =
      (partialD d (partialD e (fun y => G y i j)) x : ℂ) := (h i j).2.2 d e
  let R : Tensor := fun i j => δ^2 * G x i j
  have hr : Matrix.of Dust.flat + R = trialMetric δ G x := by
    ext i j
    change Dust.flat i j + δ^2 * G x i j = RelMotion.flat i j + δ^2 * G x i j
    rw [RelMotion.flat_eq]
  have hi' : ∀ i j, hRead x (hInverse (hArg z.1 z.2.2) i j) =
      ((Matrix.of Dust.flat + R)⁻¹ i j : ℂ) := hi.2 x R (fun i j => (h i j).1)
  rw [hr] at hi'
  obtain ⟨hn,hb,hbd⟩ := hs
  have hF (d i j : Index) : hRead x (hFirst χ z.1 z.2.1 z.2.2 d i j) =
      (partialD d (fun y => shiftJetField χ z.2.1 G x y i j) 0 : ℂ) := by
    rw [shift_jet_eq,shift_partial_expand]
    simp only [hFirst,map_sum,hRead_mul,hb,hg,Complex.ofReal_sum,Complex.ofReal_mul]
  have hS (d e i j : Index) : hRead x (hSecond χ z.1 z.2.1 z.2.2 d e i j) =
      (shiftPartial χ z.2.1 d (shiftPartial χ z.2.1 e (fun y => G y i j)) x : ℂ) := by
    rw [shift_second_expand χ _ hn (hG i j)]
    simp only [hSecond,map_sum,hRead_mul,hb,hbd,hg,hess,map_add,Complex.ofReal_sum,
      Complex.ofReal_mul,Complex.ofReal_add,Finset.mul_sum,mul_add]
  have hQ := hQuad_read (g := shiftJetField χ z.2.1 G x) (p := 0)
    (J := (trialMetric δ G x)⁻¹) hF hi'
  have hd : z.1.1.1 = δ := congrArg Prod.fst ha
  intro i j
  change _ = (shiftRhs χ z.2.1 δ G 0 x i j : ℂ)
  simp only [hRhs,shiftRhs,metricTraceD2,shiftTrace,map_add,map_sub,map_sum,map_smul,
    hRead_mul,hRead_const,hi',hess,hS,hQ,hd,Pi.zero_apply,Matrix.zero_apply,zero_add,
    Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_sum]

end Dust.Spectral.Spatial
#print axioms Dust.Spectral.Spatial.h_rhs_read
