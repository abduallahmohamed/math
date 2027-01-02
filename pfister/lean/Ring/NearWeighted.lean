import Ring.NearWeightedKernel
import Ring.WeightedHessian

noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 1400000
open Filter Topology
variable {s : ℝ}

theorem near_shellSamples_smooth (hs : 3/2 < s-1) (b : spatialAmp) (a : Shells) :
    ∀ᶠ z in 𝓝 ((0:Motion hs),b,a), ContDiffAt ℝ ∞ (shellSamples hs) z := by
  let K := fun z : Motion hs × spatialAmp × Shells => (z.1,z.2.1)
  have hk : ContDiff ℝ ∞ K := by unfold K; fun_prop
  have ht : Tendsto K (𝓝 ((0:Motion hs),b,a)) (𝓝 (0,b)) := hk.continuous.continuousAt
  filter_upwards [ht.eventually (near_movingNewton_smooth (canonicalChart hs) b),
    ht.eventually (eventually_all.mpr fun i => near_movingGradient_smooth (canonicalChart hs) i b)]
      with z hn hg
  unfold shellSamples
  exact (hn.comp (f := K) z hk.contDiffAt).prodMk
    ((contDiffAt_pi.mpr fun i => (hg i).comp (f := K) z hk.contDiffAt).prodMk
      (contDiffAt_snd.comp _ contDiffAt_snd))

theorem near_shell_newton (hs : 3/2 < s-1) (R : ℕ → ℝ) (hR : ∀ j, 1 ≤ R j) :
    ∃ A : Motion hs × spatialAmp × Shells → Shells,
      (∀ b a, ∀ᶠ z in 𝓝 (0,b,a), ContDiffAt ℝ ∞ A z) ∧
      ∀ᶠ u in 𝓝 (0 : Motion hs), FixedBand hs R u →
      ∀ (b : sourceSpace hs) (a : Shells), SourceBands hs R b.val.1 a →
      ∀ j (p : Domain), 1 ≤ radial p.ofLp → radial p.ofLp ≤ 4 →
        let f := physicalNewton (movingDensity (canonicalChart hs) u b.val.1)
        let c := A (u,b.val.1,a) j
        sobolevEmbed (by linarith : 3/2 < s-1+2) c p = (rescale 1 (R j) f p.ofLp : ℂ) ∧
        ∀ i : Fin 3, sobolevEmbed (by linarith : 3/2 < s-1+2-1)
          (diff (s-1+2) i c) p = (rescale 2 (R j) (partialD i.succ f) p.ofLp : ℂ) := by
  obtain ⟨χ,T,hχ,hT⟩ := shell_family hs R hR
  refine ⟨T ∘ shellSamples hs,?_,?_⟩
  · intro b a
    filter_upwards [near_shellSamples_smooth hs b a] with z hz
    exact T.contDiff.contDiffAt.comp z hz
  filter_upwards [moving_bands hs R] with u hu
  intro hfix b a ha j p hl hr
  have h := hu hfix b a ha
  exact shell_read hs hχ (h j).smooth (hT _ _ h j) p hl hr

theorem near_weighted_newton (hs : 3/2 < s-1) {r : ℝ} (hr : 1 ≤ r) :
    ∃ A : Motion hs × weightedSource hs r → Shells,
      (∀ b, ∀ᶠ z in 𝓝 (0,b), ContDiffAt ℝ ∞ A z) ∧
      ∀ᶠ u in 𝓝 (0 : Motion hs), (∀ x, r/2 ≤ radial x → (canonicalChart hs).u u x = 0) →
      ∀ b : weightedSource hs r,
      ∀ j (p : Domain), 1 ≤ radial p.ofLp → radial p.ofLp ≤ 4 →
        let f := physicalNewton (movingDensity (canonicalChart hs) u (amplitude hs r b))
        let c := A (u,b) j
        sobolevEmbed (by linarith : 3/2 < s-1+2) c p = (rescale 1 (dyad r j) f p.ofLp : ℂ) ∧
        ∀ i : Fin 3, sobolevEmbed (by linarith : 3/2 < s-1+2-1)
          (diff (s-1+2) i c) p = (rescale 2 (dyad r j) (partialD i.succ f) p.ofLp : ℂ) := by
  obtain ⟨T,hT⟩ := weighted_bands hs hr
  obtain ⟨A,ha,hA⟩ := near_shell_newton hs (dyad r) (fun j => hr.trans (dyad_bound hr j))
  let L := (ContinuousLinearMap.id ℝ (Motion hs)).prodMap ((amplitude hs r).prod T)
  refine ⟨A ∘ L,?_,?_⟩
  · intro b
    have ht : Tendsto L (𝓝 (0,b)) (𝓝 (0,amplitude hs r b,T b)) := L.continuous.continuousAt
    filter_upwards [ht.eventually (ha (amplitude hs r b) (T b))] with z hz
    exact hz.comp z L.contDiff.contDiffAt
  filter_upwards [hA] with u hu
  intro hfix b
  exact hu (fixed_outside hs hr u hfix) b.val.1 (T b) (hT b)

theorem near_weighted_hessian (hs : 3/2 < s-1) {r : ℝ} (hr : 1 ≤ r) (i k : Fin 3) :
    ∃ H : Motion hs × weightedSource hs r → Shells,
      (∀ b, ∀ᶠ z in 𝓝 (0,b), ContDiffAt ℝ ∞ H z) ∧
      ∀ᶠ u in 𝓝 (0 : Motion hs), (∀ x, r/2 ≤ radial x → (canonicalChart hs).u u x = 0) →
      ∀ b : weightedSource hs r, ∀ j,
        let f := physicalNewton (movingDensity (canonicalChart hs) u (amplitude hs r b))
        OnRing hs 3 (dyad r j) (partialD k.succ (partialD i.succ f)) (H (u,b) j) := by
  obtain ⟨T,hT⟩ := weighted_bands hs hr
  obtain ⟨χ,A,hχ,hA⟩ := shell_family hs (dyad r) (fun j => hr.trans (dyad_bound hr j))
  let L := (ContinuousLinearMap.id ℝ (Motion hs)).prodMap ((amplitude hs r).prod T)
  let D := ((diff (s-1+2-1) k).comp (diff (s-1+2) i)).compLeftContinuousBounded ℕ
  refine ⟨(D.comp A) ∘ shellSamples hs ∘ L,?_,?_⟩
  · intro b
    have ht : Tendsto L (𝓝 (0,b)) (𝓝 (0,amplitude hs r b,T b)) := L.continuous.continuousAt
    filter_upwards [ht.eventually (near_shellSamples_smooth hs (amplitude hs r b) (T b))] with z hz
    exact (D.comp A).contDiff.contDiffAt.comp z (hz.comp z L.contDiff.contDiffAt)
  filter_upwards [moving_bands hs (dyad r)] with u hu
  intro hfix b j
  have h := hu (fixed_outside hs hr u hfix) b.val.1 (T b) (hT b)
  exact shell_second_order hs hχ (h j).smooth (hA _ _ h j) i k

end Dust.Spectral.Spatial
