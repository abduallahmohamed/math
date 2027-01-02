import Ring.TrialLabels
noncomputable section
open Dust.Finite Dust.Clock Dust.Spectral Filter Topology Set MeasureTheory
open scoped ContDiff
namespace Dust.RelMotion
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
set_option maxHeartbeats 1500000

def LabelMatter (δ ε t : ℝ) (R J : XY → ℝ) (V : XY → XY) (H : XY → Tensor) : Prop :=
  let L := Real.sqrt (t/ε)
  let g := fun a => perturbed δ (H a)
  let γ := fun a => gammaAt δ (R a) L (V a) (H a)
  let u := fun a => fourVelocity δ (R a) L (V a) (H a)
  let ρ := fun a => restDensity δ (g a) (γ a) (R a) ε (J a) (density a)
  0 < L ∧ ContDiff ℝ ∞ ρ ∧
    ContDiff ℝ ∞ (fun a => scaledDensity (g a) (γ a) (R a) ε (J a) (density a)) ∧
    (2 * Real.pi) * (∫ a : XY, ρ a * massFactor (g a) (γ a) (R a) ε (J a)) = Real.pi * δ^2 ∧
    (δ ≠ 0 → {a | 0 < ρ a} = {a | rad a < 1}) ∧
    ∀ a ∈ closedRegion 2, 0 < u a 0 ∧ pairing (g a) (u a) (u a) = -1 ∧
      (∀ Z, pairing (g a) (u a) (axial ![R a,0,Z]) = δ * L) ∧
      ∀ i j, ContDiffAt ℝ ∞
        (fun p => scaledMatter δ (R p) L ε (J p) (density p) (V p) (H p) i j) a

theorem label_matter {δ ε t : ℝ} {R J : XY → ℝ} {V : XY → XY} {H : XY → Tensor}
    (he : 0 < ε) (ht : 0 < t)
    (hr : ContDiff ℝ ∞ R) (hj : ContDiff ℝ ∞ J) (hv : ContDiff ℝ ∞ V)
    (hh : ∀ i j, ContDiff ℝ ∞ (fun p => H p i j))
    (hs : ∀ a ∈ closedRegion 2, ∀ i j, H a i j = H a j i)
    (hm : ∀ a ∈ closedRegion 2, MatterRegion δ (R a) ε (J a) (V a) (H a)) :
    LabelMatter δ ε t R J V H := by
  let L := Real.sqrt (t/ε)
  have hg (a : XY) (_ : a ∈ closedRegion 2) :=
    perturbed_smooth (x:=a) (contDiffAt_const (c:=δ)) (H:=H) (fun i j => (hh i j).contDiffAt)
  have hc (a : XY) (ha : a ∈ closedRegion 2) :=
    (clock_regular (contDiffAt_const (c:=δ)) hr.contDiffAt (contDiffAt_const (c:=L))
      hv.contDiffAt (H:=H) (fun i j => (hh i j).contDiffAt) (hm a ha).1).1
  have hu (a : XY) (ha : a ∈ closedRegion 2) := (hm a ha).regular L
  obtain ⟨hσ,hρ⟩ := label_smooth (G:=fun a => perturbed δ (H a)) hg hc
    (fun _ _ => hr.contDiffAt) (fun _ _ => hj.contDiffAt) hu δ
  refine ⟨Real.sqrt_pos.mpr (div_pos ht he),hρ,hσ,label_mass hu δ,label_support hu,?_⟩
  intro a ha
  have h (Z : ℝ) := clock_physical (hm a ha).1 (hs a ha) Z L
  refine ⟨(h 0).2.1,(h 0).2.2.1,fun Z => (h Z).2.2.2,?_⟩
  exact matter_smooth (contDiffAt_const (c:=δ)) hr.contDiffAt (contDiffAt_const (c:=L))
    contDiffAt_const hj.contDiffAt density_smooth.contDiffAt hv.contDiffAt
    (H:=H) (fun i j => (hh i j).contDiffAt) (hm a ha).1 (hu a ha)

theorem trial_matter {ε t : ℝ} (he : 0 < ε) {W : XY → XY}
    (hw : BaselineChart W) (hn : NewtonSmooth ε t W)
    {δ T : E → ℝ} {X V : E × XY → XY} {H : E × XY → Tensor}
    (hd : ContDiff ℝ ∞ δ) (ht : ContinuousAt T 0) (hx : ContDiff ℝ ∞ X)
    (hv : ContDiff ℝ ∞ V) (hh : ∀ i j, ContDiff ℝ ∞ (fun p => H p i j))
    (hs : ∀ p i j, H p i j = H p j i)
    (hz : δ 0 = 0) (ht0 : T 0 = t) (h0 : ∀ a, X (0,a) = deform W a) :
    ∀ᶠ z in 𝓝 (0:E), LabelMatter (δ z) ε (T z)
      (fun a => trialRadius ε X (z,a)) (fun a => trialJac X (z,a))
      (fun a => V (z,a)) (fun a => H (z,a)) := by
  have hp : 0 < T 0 := ht0.symm ▸ hn.2.2.2.1
  filter_upwards [trial_region he hw hn hd hx hv hh hz h0,ht.eventually (lt_mem_nhds hp)]
    with z hm ht'
  have hz' : ContDiff ℝ ∞ (fun a : XY => (z,a)) := contDiff_const.prodMk contDiff_id
  have hr : ContDiff ℝ ∞ (trialRadius ε X) := contDiff_const.add (contDiff_const.mul hx.fst)
  exact label_matter he ht' (hr.comp hz') ((trial_jac_smooth hx).comp hz') (hv.comp hz')
    (H:=fun a => H (z,a)) (fun i j => (hh i j).comp hz') (fun a _ => hs (z,a)) hm
end Dust.RelMotion
