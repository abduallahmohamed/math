import Ring.FreeBranch
import Ring.SelectTranslated

noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {s ε : ℝ} {hs : 3/2 < s-1} {bb : 1 < s-1}
    {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {x : E} {p : P} {W : E → XY → XY} {Z : P → XY → XY}
    {δ τ : E → ℝ} {δ' τ' : P → ℝ} {Q : P → FreeArgs bb}
    {v : E → Motion fourthOrder} {u : P → Motion hs}
    {ψ : E → SourceArray fourthOrder 8} {φ : P → SourceArray hs 8}

variable (high : FreeBranch hs 8 ε p Z δ' τ' u φ bb Q)
    (low : SolvedTube fourthOrder 8 ε x W δ τ v ψ)
    (he : ε ∈ Ioc (0:ℝ) (1/24))
    (hd : ContDiffAt ℝ ∞ δ x) (h0 : δ x = 0)
    (hl : ContDiffAt ℝ ∞ (fun y => Real.sqrt (τ y / ε)) x)
    (ha : 5 ≤ s) (hbase : Z p = W x)
    (hc : ∀ᶠ y in 𝓝 p, EqOn (Z y) (freePosition bb (Q y)) (closedRegion 2))
include high low he hd h0 hl ha hbase hc

theorem FreeBranch.translated_field :
    ∀ᶠ y in 𝓝 (p,x), δ' y.1 = δ y.2 → τ' y.1 = τ y.2 →
      ∀ (U : XY → XY) (t : XY), rad t ≤ 1/2 → EqOn U (W y.2) (closedRegion 2) →
      FreeTrace bb U t (Q y.1) →
      let B := branchMetric hs 8 (u y.1) (φ y.1)
      let C := branchMetric fourthOrder 8 (v y.2) (ψ y.2)
      B = C ∧ ∀ a, rad a < 2 → rad (a+t) < 2 →
        independentKick (δ' y.1) ε (τ' y.1) (Z y.1) (freeVelocity bb (Q y.1)) (poissonMetric B) a =
          kickForce (δ y.2) ε (τ y.2) (W y.2) (poissonMetric C) 0 (a+t) := by
  have hp : Tendsto Prod.fst (𝓝 (p,x)) (𝓝 p) := continuousAt_fst
  have hb := high.limit
  rw [hbase] at hb
  filter_upwards [low.translated_field he hd h0 hl ha high.motion high.smooth hb,
    hp.eventually high.labels,hp.eventually high.law,hp.eventually hc] with y hy hz hq hc'
  intro hδ hτ U t ht hu htr B C
  rw [hδ,hτ] at hq ⊢
  exact hy (Q y.1) U (Z y.1) t ht ⟨hz.1,hz.2.1⟩ hc' hu htr hq

theorem FreeBranch.translated_kick (a : XY) (hx : rad a < 2) :
    ∀ᶠ z in 𝓝 ((p,x),(0:XY)), let y := z.1; let t := z.2
      δ' y.1 = δ y.2 → τ' y.1 = τ y.2 →
      ∀ U, EqOn U (W y.2) (closedRegion 2) → FreeTrace bb U t (Q y.1) →
        independentKick (δ' y.1) ε (τ' y.1) (Z y.1) (freeVelocity bb (Q y.1))
          (physicalBranch hs 8 (u y.1) (φ y.1)) a =
        kickForce (δ y.2) ε (τ y.2) (W y.2)
          (physicalBranch fourthOrder 8 (v y.2) (ψ y.2)) 0 (a+t) := by
  have ht : Tendsto (fun t : XY => a+t) (𝓝 0) (𝓝 a) := by
    have hh : Continuous (fun t : XY => a+t) := by fun_prop
    simpa using hh.tendsto 0
  have hf : Tendsto Prod.fst (𝓝 ((p,x),(0:XY))) (𝓝 (p,x)) := continuousAt_fst
  have hsnd : Tendsto Prod.snd (𝓝 ((p,x),(0:XY))) (𝓝 (0:XY)) := continuousAt_snd
  filter_upwards [hf.eventually (high.translated_field low he hd h0 hl ha hbase hc),
    (ht.comp hsnd).eventually (rad_cont.continuousAt.eventually (gt_mem_nhds hx)),
    hsnd.eventually (rad_cont.continuousAt.eventually
      (gt_mem_nhds (show rad (0:XY) < 1/2 by norm_num [rad])))] with z hy hat hrad
  intro y t hδ hτ U hu htr
  exact (hy hδ hτ U t hrad.le hu htr).2 a hx hat

end Dust.Spectral.Spatial
