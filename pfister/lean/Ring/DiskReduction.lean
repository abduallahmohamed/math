import Ring.ChartLaws
noncomputable section
open Dust.Finite Dust.Clock MeasureTheory Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 430000
variable {s ε : ℝ} {Y : XY → XY}

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {hs : 3/2 < s-1} {r : ℝ}
    {z : E} {W : ℝ × E → XY → XY} {τ : ℝ × E → ℝ} {N : E → F}
    {v : ℝ × E → Motion hs} {φ : ℝ × E → SourceArray hs r}

def SmoothMatch (U : XY → XY) : Prop :=
  ∃ Z, EqOn U Z (closedRegion 2) ∧ BaselineChart Z ∧
    ∀ q, Z (verticalFlip q) = verticalFlip (Z q)

def DiskReduction (ε : ℝ) (z : E) (N : E → F) (W : ℝ × E → XY → XY)
    (τ : ℝ × E → ℝ) (B : ℝ × E → Metric) : Prop :=
  ∃ M : ℝ × E → F, ContDiffAt ℝ ∞ M (0,z) ∧ (∀ᶠ w in 𝓝 z, M (0,w) = N w) ∧
    ∀ᶠ p in 𝓝 ((0:ℝ),z), 0 < p.1 → M p = 0 →
      SmoothMatch (W p) ∧
      (∀ i j, ContDiff ℝ ∞ (fun x => poissonMetric (B p) x i j)) ∧
      MotionLaw p.1 ε (τ p) (W p) (poissonMetric (B p))

theorem SolvedTube.finish_disk
    (h : SolvedTube hs r ε ((0:ℝ),z) W Prod.fst τ v φ)
    (he : ε ∈ Ioc (0:ℝ) (1/24)) (hl : ContDiffAt ℝ ∞ τ (0,z)) (hp : 0 < τ (0,z))
    (hz : N z = 0) (hi : (fderiv ℝ N z).IsInvertible)
    (hm : DiskReduction ε z N W τ (fun y => branchMetric hs r (v y) (φ y))) :
    StationaryDustTorus := by
  classical
  let Z := fun p => if h : SmoothMatch (W p) then h.choose else W p
  have hZ (p) (hp : SmoothMatch (W p)) :
      EqOn (W p) (Z p) (closedRegion 2) ∧ BaselineChart (Z p) ∧
        ∀ q, Z p (verticalFlip q) = verticalFlip (Z p q) := by
    simp only [Z,hp,↓reduceDIte]
    exact hp.choose_spec
  have hred : TubeReduction ε z N Z τ (fun y => branchMetric hs r (v y) (φ y)) := by
    obtain ⟨M,hd,h0,hgood⟩ := hm
    refine ⟨M,hd,h0,?_⟩
    filter_upwards [hgood] with p hg
    intro hp hM
    obtain ⟨ha,hb,hc⟩ := hg hp hM
    obtain ⟨heq,hbase,hflip⟩ := hZ p ha
    exact ⟨hbase,hflip,hb,chart_motion heq hc⟩
  obtain ⟨γ,hγ,hγc,hp'⟩ := hred.curve h.classical he.1
    ((hl.div_const ε).sqrt (div_pos hp he.1).ne') hp hz hi
  have ht : Tendsto γ (𝓝[>] 0) (𝓝 ((0:ℝ),z)) := by
    rw [← hγ]
    exact hγc.tendsto.mono_left nhdsWithin_le_nhds
  refine weighted_certificate (r := r) (u := v ∘ γ) (b := φ ∘ γ) (Y := Z ∘ γ) (t := τ ∘ γ)
    hs he h.baseline ?_ ?_ ?_ ?_
  · exact (show Tendsto v (𝓝 ((0:ℝ),z)) (𝓝 0) from
      h.motion.2.1 ▸ h.motion.1.continuousAt.tendsto).comp ht
  · rw [Function.comp_apply,hγ]
    exact h.smooth.continuousAt.tendsto.comp ht
  · rw [Function.comp_apply,hγ]
    exact h.limit
  apply (hp'.and_eventually (ht.eventually (h.law.and h.labels))).mono
  rintro d ⟨⟨heq,hreg,hmot⟩,hsol,hbij,hout,_⟩
  change (γ d).1 = d at heq
  simp only [heq] at hsol
  refine ⟨hreg,hmot,chart_source he ⟨hbij,hout⟩ (chart_ok hreg.2.1) ?_ hsol⟩
  by_cases ha : SmoothMatch (W (γ d))
  · exact (hZ _ ha).1
  simp only [Function.comp_apply,Z,ha,↓reduceDIte]
  exact Set.eqOn_refl _ _

end Dust.Spectral.Spatial
