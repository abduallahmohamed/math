import Ring.TubeRep
import Ring.BranchJet
import Ring.MeridianFrame
import Ring.TubeSymmetry
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 900000

open Filter Topology
variable {s : ℝ}

open Dust.Finite Dust.Clock
variable {r ε : ℝ} {hs : 3/2 < s-1} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {u : E → Motion hs} {W : E → XY → XY} {δ t : E → ℝ} {a : SourceArray hs r}

variable {b : E → SourceArray hs r}

omit [NormedSpace ℝ E] in
theorem tube_frame (he : ε ∈ Set.Ioc (0:ℝ) (1/24)) (hy : BaselineChart (W x))
    (hw : TubeLabels hs x u ε W) :
    ∃ R : Index → Index → Space → ℝ, (∀ i j, ContDiff ℝ ∞ (R i j)) ∧
      (∀ i j, HasCompactSupport (R i j)) ∧
      ∀ᶠ y in 𝓝 x, ∀ p, rad (tubeLabel ε (W x) p) ≤ 2 →
        ∃ θ : ℝ, spin θ (atMeridian ε (W y) (tubeLabel ε (W x) p)) =
          movedPoint (canonicalChart hs) (u y) p ∧ ∀ i j, R i j p = liftSpin θ (basis i) j := by
  obtain ⟨R,hd,hc,hR⟩ := meridian_frame
  refine ⟨R,hd,hc,?_⟩
  filter_upwards [hw,tube_meridian he hy hw] with y h hm
  intro p hp
  obtain ⟨h1,h2⟩ := tube_window_bounds he hy p hp
  obtain ⟨θ,ht,hr⟩ := hR p h1 h2
  refine ⟨θ,?_,hr⟩
  rw [← hm _ hp,meridian_fixed he hy,h.2.2,h.2.2,← revolve_spin,← revolve_spin,ht]

theorem tube_metric_rep (he : ε ∈ Set.Ioc (0:ℝ) (1/24)) (hy : BaselineChart (W x))
    (hu : LocalMotion hs r x u) (hb : ContDiffAt ℝ ∞ b x) (i j : Index) :
    TubeRep (by linarith : 3/2 < s) x ε (W x) (fun y p =>
      physicalBranch hs r (u y) (b y) (movedPoint (canonicalChart hs) (u y) p) i j) := by
  obtain ⟨χ,hχ,_⟩ := ball_cut (by norm_num : (0:ℝ) < 4)
  obtain ⟨A,ha,hA⟩ := compact_newton hs χ
  let B := fun y => (u y,(b y i j).val.1)
  have hB : ContDiffAt ℝ ∞ B x := by
    have hf : ContDiff ℝ ∞ (forgetShells hs r) := by unfold forgetShells; fun_prop
    exact hf.contDiffAt.comp (f := fun y => (u y,b y i j)) x
      (hu.1.prodMk (contDiffAt_pi.mp (contDiffAt_pi.mp hb i) j))
  have hd : ContDiffAt ℝ ∞ A (B x) := by unfold B; rw [hu.2.1]; exact ha _
  refine ⟨fun y => A (B y),hd.comp x hB,?_⟩
  have hv : Tendsto u (𝓝 x) (𝓝 0) := hu.2.1 ▸ hu.1.continuousAt.tendsto
  filter_upwards [hv.eventually hA] with y h
  intro p hp
  have hz := h (b y i j).val.1 p
  simp only [hχ _ ((tube_window_bounds he hy _ hp).2.trans (by norm_num)),one_mul] at hz
  exact hz

theorem tube_jet_rep (hu : LocalMotion hs r x u) (hb : ContDiffAt ℝ ∞ b x)
    (a i j : Index) (ε : ℝ) (Y : XY → XY) :
    TubeRep (by linarith : 3/2 < s) x ε Y (fun y p =>
      partialD a (fun q => physicalBranch hs r (u y) (b y) q i j)
        (movedPoint (canonicalChart hs) (u y) p)) := by
  obtain ⟨A,ha,hA⟩ := branch_jet_global hu hb a i j
  exact ⟨A,ha,hA.mono fun _ h p _ => h p⟩

end Dust.Spectral.Spatial
