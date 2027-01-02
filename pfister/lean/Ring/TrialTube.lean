import Ring.DustTube
noncomputable section
open Dust.Finite Dust.Clock Dust.RelMotion Set Filter Topology
open scoped ContDiff
namespace Dust.Spectral

def chartMatter (δ ε t : ℝ) (W V : XY → XY) (H : XY → Tensor) : Prop :=
  let R := fun a => 1 + ε * (deform W a).1
  let J := fun a => (fderiv ℝ (deform W) a).det
  let ρ := spatialDensity ε (revolve ε (undo W)) (labelRest δ ε t R J V H)
  LabelMatter δ ε t R J V H ∧ SpatialMatter ε (deform W) ρ ∧
    ∃ T : Tube, T.X = scaledSection ε (deform W) ∧ T.rate = lapRate δ ε ∧
      (∀ x, 0 < ρ x ↔ ∃ a θ, radiusSq a < 1 ∧ T.point a θ = x) ∧
      (∀ f : Dust.Fields, f.rho = ρ → ∀ x, x ∈ f.support ↔
        ∃ a θ, radiusSq a ≤ 1 ∧ T.point a θ = x)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
set_option maxHeartbeats 1500000

theorem trial_tube {ε t : ℝ} (he : ε ∈ Ioc (0:ℝ) (1/24))
    {δ T : E → ℝ} {W V : E × XY → XY} {H : E × XY → Tensor}
    (hd : ContDiff ℝ ∞ δ) (ht : ContinuousAt T 0) (hw : ContDiff ℝ ∞ W)
    (hv : ContDiff ℝ ∞ V) (hh : ∀ i j, ContDiff ℝ ∞ (fun p => H p i j))
    (hs : ∀ p i j, H p i j = H p j i) (hz : δ 0 = 0) (ht0 : T 0 = t)
    (hn : NewtonSmooth ε t (fun a => W (0,a)))
    (hb : BaselineChart (fun a => W (0,a))) :
    ∀ᶠ z in 𝓝 (0:E), 0 < δ z → BaselineChart (fun a => W (z,a)) →
      (∀ a, W (z,verticalFlip a) = verticalFlip (W (z,a))) →
      chartMatter (δ z) ε (T z) (fun a => W (z,a)) (fun a => V (z,a)) (fun a => H (z,a)) := by
  let X := fun p : E × XY => p.2 + W p
  have hx : ContDiff ℝ ∞ X := contDiff_snd.add hw
  filter_upwards [trial_matter he.1 hb hn hd ht hx hv hh hs hz ht0 (fun _ => rfl)]
    with z hm
  intro hp hc hf
  have hρ := matter_from_labels he hp.ne' hc hf hm
  exact ⟨hm,hρ,dust_tube he hp hc hρ⟩

def sectionVelocity (W : XY → XY) (a : XY) :=
  Real.sqrt (speedSq a) • fderiv ℝ (deform W) a (-a.2,a.1)

lemma sectionVelocity_smooth {W : XY → XY} (hw : ContDiff ℝ ∞ W) :
    ContDiff ℝ ∞ (sectionVelocity W) := by
  have hx : ContDiff ℝ ∞ (deform W) := contDiff_id.add hw
  have hs : ContDiff ℝ ∞ (fun a => Real.sqrt (speedSq a)) :=
    speed_smooth.sqrt (fun a => (clock_positive a).ne')
  exact hs.smul ((hx.fderiv_right (by simp)).clm_apply (contDiff_snd.neg.prodMk contDiff_fst))

theorem spatial_branch :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ t W, NewtonSmooth ε t W ∧
      SpatialChart (revolve ε (deform W)) (revolve ε (undo W)) ∧
      ∀ H : ℝ × XY → Tensor, (∀ i j, ContDiff ℝ ∞ (fun p => H p i j)) →
      (∀ p i j, H p i j = H p j i) →
      ∀ᶠ δ in 𝓝[>] (0:ℝ), chartMatter δ ε t W (sectionVelocity W) (fun a => H (δ,a)) := by
  filter_upwards [coordinate_branch univ univ_mem] with ε he
  obtain ⟨hi,z,_,_,_,_,_,_,_,_,W,hw,_,hn,hf⟩ := he
  refine ⟨z.2,W,hn,spatial_chart hi hw hf,?_⟩
  intro H hh hs
  have hm := trial_tube (δ:=id) (T:=fun _ => z.2) (W:=fun p => W p.2)
    (V:=fun p => sectionVelocity W p.2) hi contDiff_id continuousAt_const
    (hw.smooth.comp contDiff_snd) ((sectionVelocity_smooth hw.smooth).comp contDiff_snd)
    hh hs rfl rfl hn hw
  filter_upwards [hm.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with δ hd hp
  exact hd hp hw hf
end Dust.Spectral
