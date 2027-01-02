import Ring.FreeCompareKick
import Ring.GainBranch
noncomputable section
open Dust.Finite Filter Topology Set
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

variable {a b c : ℝ}

theorem free_lower_trans (ba : 1 < a-1) (bb : 1 < b-1) (bc : 1 < c-1)
    (h : b ≤ a) (g : c ≤ b) (q : FreeArgs ba) :
    freeLower bb bc g (freeLower ba bb h q) = freeLower ba bc (g.trans h) q := by
  have ha : 1 < a := by linarith
  have hb : 1 < b := by linarith
  have hc : 1 < c := by linarith
  have hv (v : DiskVector ha) :
      lowerVector hb hc g (lowerVector ha hb h v) = lowerVector ha hc (g.trans h) v :=
    Prod.ext (lowerDisk_trans ha hb hc h g v.1) (lowerDisk_trans ha hb hc h g v.2)
  refine Prod.ext (Prod.ext (hv (diskArgs ba q.1).1) ?_) (hv q.2)
  change lowerWeight bb bc (by linarith) (lowerWeight ba bb (by linarith) (diskArgs ba q.1).2) =
    lowerWeight ba bc (by linarith) (diskArgs ba q.1).2
  apply weight_ext
  rw [lower_weight_value,lower_weight_value,lower_weight_value]

theorem free_compat_via_lower {ba : 1 < a-1} {bb : 1 < b-1} {bc : 1 < c-1}
    {ha : 1 < a} {hb : 1 < b} {hc : 1 < c} (h : b ≤ a) (g : c ≤ b)
    {F : FreeArgs ba → DiskVector ha} {G : FreeArgs bb → DiskVector hb}
    {H : FreeArgs bc → DiskVector hc} {q : FreeArgs ba}
    (hf : ∀ᶠ z in 𝓝 q, H (freeLower ba bc (g.trans h) z) = lowerVector ha hc (g.trans h) (F z))
    (hg : ∀ᶠ z in 𝓝 (freeLower ba bb h q), H (freeLower bb bc g z) = lowerVector hb hc g (G z)) :
    ∀ᶠ z in 𝓝 q, G (freeLower ba bb h z) = lowerVector ha hb h (F z) := by
  filter_upwards [hf,(freeLower ba bb h).continuous.continuousAt.eventually hg] with z hz hw
  rw [free_lower_trans,hz] at hw
  apply vectorValue_ext
  intro p hp
  rw [lowerVector_value ha hb h (F z) hp,← lowerVector_value hb hc g _ hp,
    ← hw,lowerVector_value ha hc (g.trans h) _ hp]

end Dust.Spectral.Spatial
