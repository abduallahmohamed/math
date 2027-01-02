import Ring.WeightedSource
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 320000

open Filter Topology
variable {s : ℝ}

theorem weighted_newton (hs : 3/2 < s-1) {r : ℝ} (hr : 1 ≤ r) :
    ∃ A : Motion hs × weightedSource hs r → Shells,
      (∀ b, ContDiffAt ℝ ∞ A (0,b)) ∧
      ∀ᶠ u in 𝓝 (0 : Motion hs), (∀ x, r/2 ≤ radial x → (canonicalChart hs).u u x = 0) →
      ∀ b : weightedSource hs r,
      ∀ j (p : Domain), 1 ≤ radial p.ofLp → radial p.ofLp ≤ 4 →
        let f := physicalNewton (movingDensity (canonicalChart hs) u (amplitude hs r b))
        let c := A (u,b) j
        sobolevEmbed (by linarith : 3/2 < s-1+2) c p = (rescale 1 (dyad r j) f p.ofLp : ℂ) ∧
        ∀ i : Fin 3, sobolevEmbed (by linarith : 3/2 < s-1+2-1)
          (diff (s-1+2) i c) p = (rescale 2 (dyad r j) (partialD i.succ f) p.ofLp : ℂ) := by
  obtain ⟨T,hT⟩ := weighted_bands hs hr
  obtain ⟨A,ha,hA⟩ := shell_newton hs (dyad r) (fun j => hr.trans (dyad_bound hr j))
  let L := (ContinuousLinearMap.id ℝ (Motion hs)).prodMap ((amplitude hs r).prod T)
  refine ⟨A ∘ L,fun b => (ha (amplitude hs r b) (T b)).comp (f := L) (0,b)
    L.contDiff.contDiffAt,?_⟩
  filter_upwards [hA] with u hu
  intro hfix b
  exact hu (fixed_outside hs hr u hfix) b.val.1 (T b) (hT b)

end Dust.Spectral.Spatial
