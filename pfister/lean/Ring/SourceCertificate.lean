import Ring.EinsteinSource
noncomputable section
open Dust.Finite Real Set Filter Topology
open scoped ContDiff
namespace Dust.Spectral

theorem source_root :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ t W B C, NewtonSmooth ε t W ∧ BaselineChart W ∧
      (∀ x, W (verticalFlip x) = verticalFlip (W x)) ∧
      B = sourceLimit ε W ∧ 0 ≤ C ∧ DecaySource C B ∧
      (∀ i j, ContDiff ℝ ∞ (fun x => poissonMetric B x i j)) ∧
      SourceLaw 0 ε t W B ∧ MotionLaw 0 ε t W (poissonMetric B) ∧ farMass B = π := by
  filter_upwards [coordinate_branch univ univ_mem] with ε he
  obtain ⟨hi,z,_,_,_,_,_,_,_,_,W,hw,_,hn,hf⟩ := he
  obtain ⟨C,hc,hb⟩ := limit_source_decay hi hw
  exact ⟨z.2,W,sourceLimit ε W,C,hn,hw,hf,rfl,hc,hb,limitMetric_smooth hi hw,
    (einsteinSource_zero hi hw _ _).symm,limit_motion hi hw hn,farMass_limit hi hw⟩

theorem source_certificate {ε C : ℝ} {W : XY → XY} (he : ε ∈ Ioc (0:ℝ) (1/24))
    (hw : BaselineChart W) {B : ℝ → Dust.Metric} {Y : ℝ → XY → XY} {s : ℝ → ℝ}
    (hc : 0 ≤ C)
    (hl : ∀ i : Fin 3, ∀ x, Tendsto (fun d => B d x i.succ i.succ)
      (𝓝[>] (0:ℝ)) (𝓝 (sourceLimit ε W x i.succ i.succ)))
    (hb : ∀ᶠ d in 𝓝[>] (0:ℝ), DecaySource C (B d))
    (hs : ∃ᶠ d in 𝓝[>] (0:ℝ),
      let U := poissonMetric (B d)
      TrialData d ε (s d) (Y d) U ∧ MotionLaw d ε (s d) (Y d) U ∧
      SourceLaw d ε (s d) (Y d) (B d) ∧
      (candidate d ε (s d) (Y d) U).contracted = 0) :
    StationaryDustTorus := by
  refine poisson_certificate (Y:=Y) (s:=s) he hw hc hl hb ?_
  apply (hs.and_eventually hb).mono
  rintro d ⟨⟨ht,hm,hr,hz⟩,hd⟩
  exact ⟨ht,hm,(ht.reduced_iff_source hc hd).mpr hr,hz⟩

end Dust.Spectral
