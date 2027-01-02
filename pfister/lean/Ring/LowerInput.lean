import Ring.LapInduction
import Ring.ShiftRemainder
noncomputable section
open Dust.Finite Dust.Clock Set Filter Topology
namespace Dust.Spectral
variable {a b : ℝ}
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096

def lowerWeight (ha : 1 < a) (hb : 1 < b) (h : b ≤ a) : WeightH ha →L[ℝ] WeightH hb :=
  let L := (realPlane ha).subtypeL.comp (vanish ha (closedRegion (3/2))ᶜ).subtypeL
  (weightProject hb).comp ((ContinuousLinearMap.fst ℝ Coeff Coeff).comp
    ((inclusion h).comp ((ContinuousLinearMap.inl ℝ Coeff Coeff).comp L)))

lemma lower_weight_value (ha : 1 < a) (hb : 1 < b) (h : b ≤ a) (w : WeightH ha) :
    weightValue hb (lowerWeight ha hb h w) = weightValue ha w := by
  let z := (inclusion h (w.val.val,0)).1
  have hz : z ∈ realPlane hb := by
    intro p
    rw [show sobolevEmbed hb z p = sobolevEmbed ha w.val.val p from
      lower_embed hb ha h (w.val.val,0) p]
    exact w.val.property p
  have he (p : XY) : realAt hb (Finite.xy.symm p) z = weightValue ha w p :=
    congrArg Complex.re (lower_embed hb ha h (w.val.val,0) (Finite.xy.symm p))
  have hv : (⟨z,hz⟩ : realPlane hb) ∈ vanish hb (closedRegion (3/2))ᶜ := by
    intro p hp
    exact (he p).trans (w.property p hp)
  let v : WeightH hb := ⟨_,hv⟩
  change weightValue hb (weightProject hb v.val.val) = _
  rw [weightProject_id]
  exact funext he

lemma weight_ext {ha : 1 < a} {v w : WeightH ha}
    (he : weightValue ha v = weightValue ha w) : v = w := by
  apply Subtype.ext
  apply Subtype.ext
  apply sobolevEmbed_injective ha
  ext p : 1
  have h₁ : Represents ha v.val.val (weightValue ha v) := realPlane_rep ha v.val
  have h₂ : Represents ha w.val.val (weightValue ha w) := realPlane_rep ha w.val
  rw [h₁ p,h₂ p,he]

def lowerInput (ba : 1 < a-1) (bb : 1 < b-1) (h : b ≤ a) : DiskInput ba →L[ℝ] DiskInput bb :=
  (lowerVector (show 1 < a by linarith) (show 1 < b by linarith) h).prodMap
    (lowerWeight ba bb (by linarith))

def lowerField (ha : 1 < a) (hb : 1 < b) (h : b ≤ a) : DiskOutput ha →L[ℝ] DiskOutput hb :=
  lowerVector ha hb h

lemma lower_reference (ba : 1 < a-1) (bb : 1 < b-1) (h : b ≤ a) :
    lowerInput ba bb h (referenceInput ba) = referenceInput bb := by
  refine Prod.ext (map_zero (lowerVector (show 1 < a by linarith) (show 1 < b by linarith) h)) ?_
  change lowerWeight ba bb (by linarith) (diskDensity ba) = diskDensity bb
  apply weight_ext
  rw [lower_weight_value,diskDensity_eq,diskDensity_eq]

lemma lower_shift_path (ba : 1 < a-1) (bb : 1 < b-1) (h : b ≤ a)
    (U : XY → XY) (X : XY → DiskInput ba) (Y : XY → DiskInput bb) :
    let ha : 1 < a := by linarith
    let hb : 1 < b := by linarith
    (∀ v : XY, rad v ≤ 1/2 → ∀ x ∈ closedRegion 2,
      deform (vectorValue ha (diskArgs ba (X v)).1) x = deform U (x+v)) →
    (∀ v : XY, rad v ≤ 1/2 → ∀ x ∈ closedRegion 2,
      deform (vectorValue hb (diskArgs bb (Y v)).1) x = deform U (x+v)) →
    (∀ᶠ v in 𝓝 (0:XY), ∀ x, weightValue ba (diskArgs ba (X v)).2 x = density (x+v)) →
    (∀ᶠ v in 𝓝 (0:XY), ∀ x, weightValue bb (diskArgs bb (Y v)).2 x = density (x+v)) →
    lowerInput ba bb h ∘ X =ᶠ[𝓝 (0:XY)] Y := by
  intro ha hb hx hy hw hw'
  have hh := shift_shape_compat (hr:=ha) (ha:=hb) h (V:=fun v => (diskArgs ba (X v)).1)
    (W:=fun v => (diskArgs bb (Y v)).1) hx hy
  filter_upwards [hh,hw,hw'] with v hv h₁ h₂
  refine Prod.ext hv ?_
  change lowerWeight ba bb (by linarith) (diskArgs ba (X v)).2 = (diskArgs bb (Y v)).2
  apply weight_ext
  rw [lower_weight_value,funext h₁,funext h₂]
end Dust.Spectral
