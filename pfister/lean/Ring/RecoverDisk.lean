import Ring.WeakIdentity
import Ring.ForceResponse

noncomputable section
open Dust.Finite MeasureTheory
namespace Dust.Spectral
variable {r : ℝ}

/-- Agreement of the specified Sobolev coefficients with both components
of the untrimmed signed force on the label disk. -/
def DiskAgrees (h : 1 < r) (z : Pair) (u : XY → XY) (w : XY → ℝ)
    (U V : XY → Scalar) : Prop :=
  ∀ᵐ p : Plane ∂volume, xy p ∈ closedRegion 2 →
    sobolevEmbed h z.1 p = (signedField u (closedRegion (3/2)) w U (deform u (xy p)) : ℂ) ∧
    sobolevEmbed h z.2 p = (signedField u (closedRegion (3/2)) w V (deform u (xy p)) : ℂ)

theorem recover_disk {z v : Pair} {u : XY → XY} {w : XY → ℝ} {U V : XY → Scalar}
    (h : 1 < r) (hv : RealPair v (localSigned u w U) (localSigned u w V))
    (hz : realize r z = realize 0 v) : DiskAgrees h z u w U V := by
  have hz₁ : represent r z.1 = (v.1 : Field) := (congrArg Prod.fst hz).trans (zero_rep v.1)
  have hz₂ : represent r z.2 = (v.2 : Field) := (congrArg Prod.snd hz).trans (zero_rep v.2)
  unfold DiskAgrees
  filter_upwards [sobolevEmbed_ae h _ _ hz₁,sobolevEmbed_ae h _ _ hz₂,hv.1,hv.2]
    with p ha hb hc hd
  intro hp
  have he : (xy p).1^2+(xy p).2^2 ≤ 4 := by
    change (xy p).1^2+(xy p).2^2 ≤ 2^2 at hp
    linarith
  rw [← ha,← hb,hc,hd]
  have hs : closedRegion (3/2) ⊆ closedRegion (3/2) := Set.Subset.rfl
  simp only [localSigned,diskCutoff_one he,one_mul,trim_field hs,deform,trim_disk u hp,true_and]

end Dust.Spectral
#print axioms Dust.Spectral.recover_disk
