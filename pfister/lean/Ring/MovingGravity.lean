import Ring.JetAffine
import Ring.FlatResidual

noncomputable section
open Dust.Finite Dust.Clock Set Filter Topology
namespace Dust.Spectral
variable {a : ℝ} {n : ℕ}
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 2048

def movingGravity (b : 1 < a-1) (hn : a ≤ 2*n) (e : ThinIndex)
    (z : motionGraph (show 1 < a by linarith) × ℝ) :=
  restrictedRing b hn (referenceCap b) e
    (referenceInput b + changeShape b (positionPart _ z))

def fixedGravity (b : 1 < a-1) (hn : a ≤ 2*n)
    (z : motionGraph (show 1 < a by linarith) × ℝ) :=
  restrictedFlat b hn (referenceCap b)
    (referenceInput b + changeShape b (positionPart _ z))

lemma reference_near (b : 1 < a-1) (hn : a ≤ 2*n) :
    let h : 1 < a := by linarith
    ∃ s ∈ 𝓝 (referenceInput b), ∀ᶠ e in 𝓝[>] (0:ℝ),
      ∀ he : e ∈ Ioc (0:ℝ) (1/24), ∀ y ∈ s,
      let f := restrictedRing b hn (referenceCap b) ⟨e,he⟩
      let g := restrictedFlat b hn (referenceCap b)
      DifferentiableAt ℝ f y ∧ DifferentiableAt ℝ g y ∧
      DiskForceEq h (diskResult h (f y)) (vectorValue h (diskArgs b y).1)
        (weightValue b (diskArgs b y).2) (radialPart e 1 0) (radialPart e 0 1) := by
  intro h
  obtain ⟨η,hη,hc⟩ := restricted_c1 b hn (referenceCap b)
  have h1 : Continuous (fun y => (diskArgs b y).1) :=
    (continuous_fst : Continuous (Prod.fst : DiskParams b → DiskVector h))
  have h2 : Continuous (fun y => (diskArgs b y).2) :=
    (continuous_snd : Continuous (Prod.snd : DiskParams b → WeightH b))
  have h1' := h1.norm
  have h2' := (continuous_subtypeVal.comp (continuous_subtypeVal.comp h2)).norm
  have o₁ := isOpen_lt h1' (continuous_const (y := η))
  have o₂ := isOpen_lt h2' (continuous_const (y := referenceCap b))
  have hs := (o₁.inter o₂).mem_nhds (x := referenceInput b)
    ⟨reference_zero b hη,reference_cap b⟩
  refine ⟨_,hs,?_⟩
  filter_upwards [hc] with e he
  obtain ⟨_,hd⟩ := he
  intro _ y hy
  obtain ⟨hf,hg,hm,_⟩ := hd y hy.1 hy.2
  exact ⟨hf.differentiableAt one_ne_zero,hg.differentiableAt one_ne_zero,hm⟩

theorem gravity_limit (b : 1 < a-1) (hn : a ≤ 2*n) :
    RestrictedJetLimit (movingGravity b hn) (fixedGravity b hn) 0 := by
  let h : 1 < a := by linarith
  refine (reference_limit b hn).affine ((changeShape b).comp (positionPart h)) ?_
  obtain ⟨s,hs,hd⟩ := reference_near b hn
  refine ⟨s,hs,?_⟩
  filter_upwards [hd] with e he
  intro hi y hy
  obtain ⟨hf,hg,_⟩ := he hi y hy
  exact ⟨hf,hg⟩

theorem gravity_near (b : 1 < a-1) (hn : a ≤ 2*n) :
    let h : 1 < a := by linarith
    ∃ s ∈ 𝓝 (0 : motionGraph h × ℝ), ∀ᶠ e in 𝓝[>] (0:ℝ),
      ∀ he : e ∈ Ioc (0:ℝ) (1/24), ∀ z ∈ s,
      DifferentiableAt ℝ (movingGravity b hn ⟨e,he⟩) z ∧
      DifferentiableAt ℝ (fixedGravity b hn) z ∧
      DiskForceEq h (diskResult h (movingGravity b hn ⟨e,he⟩ z))
        (vectorValue h (positionPart h z)) density (radialPart e 1 0) (radialPart e 0 1) := by
  intro h
  obtain ⟨s,hs,hd⟩ := reference_near b hn
  let L := (changeShape b).comp (positionPart h)
  let T := fun z => referenceInput b + L z
  have ht : Differentiable ℝ T := fun z => (L.hasFDerivAt.const_add (referenceInput b)).differentiableAt
  have hs' : s ∈ 𝓝 (T 0) := by simpa [T] using hs
  refine ⟨T ⁻¹' s,ht.continuous.continuousAt.preimage_mem_nhds hs',?_⟩
  filter_upwards [hd] with e he
  intro hi z hz
  obtain ⟨hf,hg,hm⟩ := he hi (T z) hz
  have hx : (diskArgs b (T z)).1 = positionPart h z := zero_add _
  have hw : (diskArgs b (T z)).2 = diskDensity b := add_zero _
  rw [hx,hw,diskDensity_eq] at hm
  exact ⟨hf.comp z (ht z),hg.comp z (ht z),hm⟩

end Dust.Spectral
