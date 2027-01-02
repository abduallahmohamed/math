import Ring.RepCfour
import Ring.MetricHigh
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

open Filter Topology
open scoped ContDiff
namespace Dust.Spectral.Spatial

theorem lap_cfour {f : Space → ℝ} {p : Space} {a : Coeff}
    (hd : ContDiff ℝ 2 f)
    (ha : ∀ᶠ x in 𝓝 p, sobolevEmbed (s:=4) (by norm_num) a (WithLp.toLp 2 x) =
      (spaceLap f x : ℂ)) : ContDiffAt ℝ 4 f p := by
  obtain ⟨χ,hχ,hc,hs,_,he⟩ := exists_contDiff_tsupport_subset (n:=⊤) ha
  let C : FullCut := ⟨χ,hs,hc,Set.subset_univ _⟩
  obtain ⟨z,hz⟩ := metric_high_local (s:=4) (by norm_num) C hd (a:=a)
    (fun q hq => hχ hq)
  have ht : ContDiff ℝ 4 (χ * f) :=
    rep_contDiff (n:=4) hz (by norm_num) (hs.continuous.mul hd.continuous)
  have hn : χ p ≠ 0 := by rw [he]; norm_num
  apply (ht.contDiffAt.div (hs.of_le (by simp : (4:ℕ∞ω) ≤ ∞)).contDiffAt hn).congr_of_eventuallyEq
  filter_upwards [hs.continuous.continuousAt.eventually_ne hn] with x hx
  exact (mul_div_cancel_left₀ (f x) hx).symm

theorem branch_cfour {s : ℝ} (hs : 3/2 < s-1) (r : ℝ) :
    ∀ᶠ u in 𝓝 (0 : Motion hs), ∀ b : SourceArray hs r, ∀ i j, ∀ p : Space, ∀ a : Coeff,
      (∀ᶠ x in 𝓝 p, sobolevEmbed (s:=4) (by norm_num) a (WithLp.toLp 2 x) =
        (branchMetric hs r u b x i j : ℂ)) →
      ContDiffAt ℝ 4 (fun x => physicalBranch hs r u b x i j) p := by
  filter_upwards [branch_classical hs r] with u hu
  intro b i j p a ha
  obtain ⟨hd,he⟩ := hu b i j
  apply lap_cfour hd (a:=a)
  rwa [he]

end Dust.Spectral.Spatial
