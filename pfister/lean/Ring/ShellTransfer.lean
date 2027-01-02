import Ring.ShellDilation
import Ring.ShellJoin
import Ring.ShellFamily
noncomputable section
open MeasureTheory FourierTransform TemperedDistribution
open scoped BoundedContinuousFunction ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 900000
variable {s : ℝ}

def OnRing (hs : 3/2 < s) (q : ℕ) (R : ℝ) (f : Space → ℝ) (x : Coeff) :=
  ∀ p : Domain, 1 ≤ radial p.ofLp → radial p.ofLp ≤ 4 →
    sobolevEmbed hs x p = (rescale q R f p.ofLp : ℂ)

theorem ring_transfer (hs : 3/2 < s) (q : ℕ) (c : ℝ) (hc : 0 < c) :
    ∃ T : Coeff →L[ℝ] Coeff, ∀ R f x, OnRing hs q R f x →
      ∀ p : Domain, 1 ≤ c * radial p.ofLp → c * radial p.ofLp ≤ 4 →
        sobolevEmbed hs (T x) p = (rescale q (R*c) f p.ofLp : ℂ) := by
  obtain ⟨A,hA⟩ := dilation_exists hs c hc
  refine ⟨c^q • A,fun R f x hx p hl hr => ?_⟩
  have he : radial (c • p).ofLp = c * radial p.ofLp := by
    change radial (c • p.ofLp) = _
    rw [radial_scale,abs_of_pos hc]
  change sobolevEmbed hs (c^q • A x) p = _
  rw [map_smul,smul_apply,hA,hx _ (hl.trans_eq he.symm) (he.trans_le hr)]
  change c^q • ((R^q * f (R • (c • p.ofLp)) : ℝ) : ℂ) =
    (((R*c)^q * f ((R*c) • p.ofLp) : ℝ) : ℂ)
  rw [smul_smul,mul_pow,Complex.real_smul]
  push_cast
  ring

end Dust.Spectral.Spatial
