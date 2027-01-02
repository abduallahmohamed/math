import Ring.NewtonSlice
noncomputable section
open Dust.Finite Dust.Clock MeasureTheory Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 430000
variable {s ε : ℝ} {Y : XY → XY}

set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
variable {k : 1 < s} {z : StateAt k} {hs : 3/2 < s-1}
    {v : ℝ × StateAt k → Motion hs} {φ : ℝ × StateAt k → SourceArray hs 8}

def ReducedCurve (k : 1 < s) (ε : ℝ) (Y : XY → XY) (z : StateAt k)
    (B : ℝ × StateAt k → Metric) (ψ : ℝ → StateAt k) : Prop :=
  ψ 0 = z ∧ ContDiffAt ℝ ∞ ψ 0 ∧
  (∀ᶠ d in 𝓝 (0:ℝ), let W := stateChart k Y z (d,ψ d); let A := B (d,ψ d);
    0 < (ψ d).2 ∧ ChartOK W ∧ ChartMirror W ∧ ContDiff ℝ 2 (deform W) ∧
      ClassicalSource A ∧ FieldMirror (poissonMetric A) ∧
      SourceLaw d ε (ψ d).2 W A ∧ MotionLaw d ε (ψ d).2 W (poissonMetric A) ∧
      RepresentsMotion k ε Y z B (d,ψ d) 0) ∧
  ∀ᶠ y in 𝓝 ((0:ℝ),z), RepresentsMotion k ε Y z B y 0 ↔ ψ y.1 = y.2

theorem SolvedTube.reduced_curve
    (h : SolvedTube hs 8 ε ((0:ℝ),z) (stateChart k Y z) Prod.fst (fun y => y.2.2) v φ)
    (he : ε ∈ Ioc (0:ℝ) (1/24)) (hy : BaselineChart Y) (hm : ChartMirror Y)
    (hp : 0 < z.2) (ha : 1 < s-2) (hn : ∃ n : ℕ, s = n)
    (heq : EqOn Y (vectorValue k (positionPart k z)) (closedRegion 2))
    {N : StateAt k → mirrorDisk k × ℝ} (hnv : NewtonValues k ε z N)
    (hz : N z = 0) (hi : (fderiv ℝ N z).IsInvertible) :
    ∃ ψ, ReducedCurve k ε Y z (fun q => branchMetric hs 8 (v q) (φ q)) ψ := by
  obtain ⟨M,hM,hrep⟩ := h.residual he hy hm hp ha hn heq
  have ht : Tendsto (fun w => ((0:ℝ),w)) (𝓝 z) (𝓝 ((0:ℝ),z)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hN : ∀ᶠ w in 𝓝 z, M (0,w) = N w := by
    filter_upwards [ht.eventually hrep,h.newton_slice he hy hm hp ha hn heq hnv] with w hw hw'
    exact hw.unique hw'
  obtain ⟨ψ,hψ,hd,hsol,huniq⟩ := Inversion.motion_branch hM hN hz hi
  have ht' : Tendsto (fun d => (d,ψ d)) (𝓝 0) (𝓝 ((0:ℝ),z)) :=
    tendsto_id.prodMk_nhds (hψ ▸ hd.continuousAt.tendsto : Tendsto ψ (𝓝 0) (𝓝 z))
  have hpos : ∀ᶠ y in 𝓝 ((0:ℝ),z), 0 < y.2.2 := continuousAt_snd.snd.eventually (lt_mem_nhds hp)
  refine ⟨ψ,hψ,hd,?_,?_⟩
  · filter_upwards [ht'.eventually h.labels,ht'.eventually h.law,ht'.eventually h.classical,
      ht'.eventually (h.state_mirror he hy hm hp ha hn),ht'.eventually hrep,
      ht'.eventually hpos,hsol] with d hl hlaw hc hf hr hp' hzero
    rw [hzero] at hr
    exact ⟨hp',⟨hl.1,hl.2.1⟩,stateChart_flip hm z _,state_deform_c2 ha hy z _,
      hc,hf,hlaw,hr.zero,hr⟩
  filter_upwards [huniq,hrep] with y hu hr
  rw [← hu]
  exact ⟨fun h' => hr.unique h',fun he' => he' ▸ hr⟩

end Dust.Spectral.Spatial
