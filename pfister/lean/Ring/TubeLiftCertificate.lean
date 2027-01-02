import Ring.TubeDescent
import Ring.AverageDisk
import Ring.TubeFullOrder
import Ring.TubeCertificate
import Ring.BranchBaseline
noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 600000
variable {s ε r : ℝ} {hs : 3/2 < s-1}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {z : E} {v : ℝ × E → Motion hs} {Y : ℝ × E → XY → XY} {τ : ℝ × E → ℝ}
  {N : E → F}

theorem lifted_tube_certificate (hr : 8 ≤ r) (he : ε ∈ Ioc (0:ℝ) (1/24))
    (hy : BaselineChart (Y (0,z)))
    (hw : ∀ᶠ y in 𝓝 ((0:ℝ),z), ∀ q, 3 < rad q → Y y q = 0)
    {A : ℝ × E → Vec} (ha : ContDiffAt ℝ ∞ A (0,z))
    (hA : ∀ᶠ y in 𝓝 ((0:ℝ),z), ∀ i (p : Domain),
      sobolevEmbed (show 3/2 < s by linarith) (A y i) p =
        (variation ε (Y y - Y (0,z)) (revolve ε (undo (Y (0,z))) p.ofLp) i : ℂ))
    (hl : ContDiffAt ℝ ∞ τ (0,z)) (hp : 0 < τ (0,z))
    (hn : ∃ n : ℕ, s = n) (hg : LabelGeometry hs r (0,z) ε Y)
    (hz : N z = 0) (hi : (fderiv ℝ N z).IsInvertible)
    (hred : ∀ v : ℝ × E → Motion hs, LocalMotion hs r (0,z) v → TubeLabels hs (0,z) v ε Y →
      ∀ φ : ℝ × E → SourceArray hs r, branchMetric hs r 0 (φ (0,z)) = sourceLimit ε (Y (0,z)) → ContDiffAt ℝ ∞ φ (0,z) →
        (∀ᶠ y in 𝓝 ((0:ℝ),z), SourceLaw y.1 ε (τ y) (Y y) (branchMetric hs r (v y) (φ y))) →
        (∀ᶠ y in 𝓝 ((0:ℝ),z), ClassicalSource (branchMetric hs r (v y) (φ y))) →
        (∀ i j, DiskFamily (show 1 < s by linarith) (0,z) (fun y q =>
          onRing ε (Y y) (physicalBranch hs r (v y) (φ y)) q i j)) →
        (∀ a i j, DiskFamily (show 1 < s by linarith) (0,z) (fun y q =>
          partialD a (fun p => physicalBranch hs r (v y) (φ y) p i j) (atMeridian ε (Y y) q))) →
        TubeReduction ε z N Y τ (fun y => branchMetric hs r (v y) (φ y))) :
    StationaryDustTorus := by

  obtain ⟨v,hv,hm⟩ := tube_motion hs he hr hy hw ha hA
  have ht : TubeLabels hs (0,z) v ε Y := by
    exact tube_descent he hy hv hw hm
  obtain ⟨a,hb⟩ := baseline_array_at hs he hy (by linarith : 4 ≤ r)
  apply tube_certificate hr he hy hv ht ((hl.div_const ε).sqrt (div_pos hp he.1).ne') hp hn hg hb hz hi
  intro φ hφ hd hsrc hc
  exact hred v hv ht φ (by rw [hφ,hb]) hd hsrc hc
    (fun i j => (onRing_full_order (by linarith) he hy hv ht hd hc i j).disk (by linarith) hn he hy)
    (fun a i j => (onRing_jet_full_order (by linarith) he hy hv ht hd hc a i j).disk (by linarith) hn he hy)

end Dust.Spectral.Spatial
