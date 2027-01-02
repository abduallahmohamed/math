import Ring.ChartTest
import Ring.MoveLaw
import Ring.SpatialChartLift
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 1400000

open Filter Topology
variable {s : ℝ} {hs : 3/2 < s-1} {u v : Vec} {P : Space → Space} {x : Coeff}
  {F : Space → ℝ} {G : Fin 3 → Space → ℝ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem law_of_chart (h : ChartRep hs u P)
    (hx : ∀ p : Domain, sobolevEmbed hs x p = (F p.ofLp : ℂ))
    (hv : ∀ i, v i =ᵐ[volume] fun p : Domain => (G i p.ofLp : ℂ))
    (he : ChartLaw P G F) : PiolaLaw hs u v x := by
  constructor
  · apply test_ext
    intro φ hk hd
    have hl := he (spaceTest φ) ((spaceTest_smooth hd).of_le (by simp)) (spaceTest_compact hk)
    rw [source_test h hx hk hd,← neg_neg (∫ y, (fderiv ℝ P y).det * F y * spaceTest φ y),
      ← hl.1,Complex.ofReal_neg,Complex.ofReal_sum,← Finset.sum_neg_distrib]
    simp only [Fin.sum_univ_three,add_apply]
    rw [chart_test h (hv 0),chart_test h (hv 1),chart_test h (hv 2)]
  intro i j
  apply test_ext
  intro φ hk hd
  have hl := he (spaceTest φ) ((spaceTest_smooth hd).of_le (by simp)) (spaceTest_compact hk)
  rw [chart_test h (hv i),chart_test h (hv j),hl.2 i j]

def SourceRep (hs : 3/2 < s-1) (x : Coeff) (b : spatialAmp) :=
  ∀ p : Domain, sobolevEmbed hs x p = ((massWeight p.ofLp * b p.ofLp : ℝ) : ℂ)

theorem physical_piola (hs : 3/2 < s-1) (L : SpaceChange E) :
    ∀ᶠ w in 𝓝 (0:E), ∀ (u : Vec) (x : Coeff) (b : spatialAmp),
      ChartRep hs u (movedPoint L w) → SourceRep hs x b →
      PiolaLaw hs u (forceCoords L (w,b)) x := by
  filter_upwards [moved_law L,moving_toCoeff L] with w hw hv
  intro u x b hu hx
  exact law_of_chart (F := fun y => massWeight y * b y) (G := pulledGrad L w b) (v := forceCoords L (w,b)) hu hx (hv b) (hw b)

end Dust.Spectral.Spatial
