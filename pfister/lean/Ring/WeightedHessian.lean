import Ring.WeightedNewton
import Ring.ShellSecond
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 350000

open Filter Topology
variable {s : ℝ}

theorem shell_second_order (hs : 3/2 < s) {χ : Cut band}
    (hχ : ∀ x, 3/4 ≤ radial x → radial x ≤ 5 → χ.val x = 1)
    {R : ℝ} {f : Space → ℝ} (hf : ContDiff ℝ 2 f) {a : Coeff}
    (h : LocalRep (s+2) a (χ.val * rescale 1 R f)) (i j : Fin 3) :
    OnRing hs 3 R (partialD j.succ (partialD i.succ f))
      (diff (s+2-1) j (diff (s+2) i a)) := by
  intro p hl hr
  have he := shell_second hs hχ hf h p hl hr i j
  convert he using 2
  ring_nf

theorem weighted_hessian (hs : 3/2 < s-1) {r : ℝ} (hr : 1 ≤ r) (i k : Fin 3) :
    ∃ H : Motion hs × weightedSource hs r → Shells,
      (∀ b, ContDiffAt ℝ ∞ H (0,b)) ∧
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
    have h := (shellSamples_smooth hs (amplitude hs r b) (T b)).comp (f := L) (0,b)
      L.contDiff.contDiffAt
    exact (D.comp A).contDiff.contDiffAt.comp _ h
  filter_upwards [moving_bands hs (dyad r)] with u hu
  intro hfix b j
  have h := hu (fixed_outside hs hr u hfix) b.val.1 (T b) (hT b)
  exact shell_second_order hs hχ (h j).smooth (hA _ _ h j) i k

end Dust.Spectral.Spatial
