import Ring.PoissonAxial
import Ring.PoissonControl
noncomputable section
open Dust.Finite Dust.Clock Real Set Filter Topology
open scoped ContDiff
namespace Dust.Spectral
variable {ε C : ℝ} {W : XY → XY}

def SourceRegular (t : ℝ) (Y : XY → XY) (B : Metric) : Prop :=
  0 < t ∧ BaselineChart Y ∧ (∀ p, Y (verticalFlip p) = verticalFlip (Y p)) ∧
    (∀ i j, ContDiff ℝ ∞ (fun x => poissonMetric B x i j)) ∧
    (∀ x i j, B x i j = B x j i) ∧ AxialMetric B

theorem uniform_trial (hc : 0 ≤ C) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ ε ∈ Ioc (0:ℝ) (1/24), ∀ t Y B,
      DecaySource C B → SourceRegular t Y B → TrialData d ε t Y (poissonMetric B) := by
  obtain ⟨N,hn⟩ := section_uniform
  filter_upwards [self_mem_nhdsWithin,strength_small (poissonBound C 1) (1/8) (by norm_num),
    strength_small N (1/4) (by norm_num)] with d hd hm hv
  rintro e he t Y B hb ⟨ht,hy,hf,hu,hs,ha⟩
  exact bounded_trial hd he ht hy hf hu (poisson_symmetric hs) (poisson_axial hc hb ha)
    (poisson_uniform hc hb) (hn Y hy) hm hv

theorem regular_certificate (he : ε ∈ Ioc (0:ℝ) (1/24)) (hw : BaselineChart W)
    {B : ℝ → Metric} {Y : ℝ → XY → XY} {s : ℝ → ℝ} (hc : 0 ≤ C)
    (hl : ∀ i : Fin 3, ∀ x, Tendsto (fun d => B d x i.succ i.succ)
      (𝓝[>] (0:ℝ)) (𝓝 (sourceLimit ε W x i.succ i.succ)))
    (hb : ∀ᶠ d in 𝓝[>] (0:ℝ), DecaySource C (B d))
    (hs : ∃ᶠ d in 𝓝[>] (0:ℝ),
      SourceRegular (s d) (Y d) (B d) ∧ MotionLaw d ε (s d) (Y d) (poissonMetric (B d)) ∧
      SourceLaw d ε (s d) (Y d) (B d) ∧
      (candidate d ε (s d) (Y d) (poissonMetric (B d))).contracted = 0) :
    StationaryDustTorus := by
  refine source_certificate (Y:=Y) (s:=s) he hw hc hl hb ?_
  apply (hs.and_eventually (hb.and (uniform_trial hc))).mono
  rintro d ⟨⟨hr,h⟩,hd,ht⟩
  exact ⟨ht ε he _ _ _ hd hr,h⟩

open Dust.RelMotion MeasureTheory in
theorem sourceLimit_axial (e : ℝ) (Y : XY → XY) : AxialMetric (sourceLimit e Y) := by
  intro θ x v w
  have h : limitDensity e Y (spin θ x) = limitDensity e Y x := by
    simp only [limitDensity,spatialDensity,revolve_spin,sectionAt_spin]
  simp only [Dust.pairing,sourceLimit,h]
  simp [Index,Fin.sum_univ_four,liftSpin,spacePart,spin,rotation,xy]
  linear_combination (-8 * π * limitDensity e Y x * (v 1 * w 1 + v 2 * w 2)) *
    cos_sq_add_sin_sq θ

open MeasureTheory in
theorem regular_seed :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∃ t Y,
      let B := sourceLimit e Y
      let U := poissonMetric B
      SourceRegular t Y B ∧ SourceLaw 0 e t Y B ∧ MotionLaw 0 e t Y U ∧
        ∀ᶠ d in 𝓝[>] (0:ℝ), TrialData d e t Y U ∧
          (∀ x, (candidate d e t Y U).continuity x = 0) ∧
          (∫ x, restIntegrand (candidate d e t Y U) x) = π * d^2 := by
  filter_upwards [coordinate_branch univ univ_mem] with e he
  obtain ⟨hi,z,_,_,_,_,_,_,_,_,Y,hw,_,hn,hf⟩ := he
  obtain ⟨C,hc,hb⟩ := limit_source_decay hi hw
  have hr : SourceRegular z.2 Y (sourceLimit e Y) :=
    ⟨hn.2.2.2.1,hw,hf,limitMetric_smooth hi hw,
      fun x i j => by simp [sourceLimit,eq_comm],sourceLimit_axial e Y⟩
  refine ⟨z.2,Y,hr,(einsteinSource_zero hi hw _ _).symm,limit_motion hi hw hn,?_⟩
  filter_upwards [uniform_trial hc] with d hd
  have ht := hd e hi _ _ _ hb hr
  exact ⟨ht,ht.conservation,ht.mass⟩

end Dust.Spectral
