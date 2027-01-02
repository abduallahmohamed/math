import Ring.Trim

noncomputable section
open Dust.Finite MeasureTheory
namespace Dust.Spectral
variable {u : XY → XY} {s : Set XY} {w : XY → ℝ} {r : ℝ}
set_option maxHeartbeats 1200000

lemma trim_field (hs : s ⊆ closedRegion (3/2)) (U : XY → Scalar) :
    signedField (trim u) s w U = signedField u s w U := by
  have e : (fun i : s => deform (trim u) i) = (fun i : s => deform u i) := by
    funext i
    have h : (i:XY).1^2+(i:XY).2^2 ≤ (3/2)^2 := hs i.property
    have h' : (i : XY) ∈ closedRegion 2 := by
      change (i:XY).1^2+(i:XY).2^2 ≤ 2^2
      linarith
    rw [deform,deform,trim_disk u h']
  rw [signedField,signedField,e]

def DiskRegular (h : 1 < r) (F G : XY → ℝ) :=
  ∃ z : Pair, ∀ᵐ p : Plane ∂volume, xy p ∈ closedRegion 2 →
    sobolevEmbed h z.1 p = (F (xy p) : ℂ) ∧ sobolevEmbed h z.2 p = (G (xy p) : ℂ)

theorem disk_restrict (h : 1 < r) (hs : s ⊆ closedRegion (3/2)) {U V : XY → Scalar}
    (hv : RegularPair r (trim u) (signedField (trim u) s w U) (signedField (trim u) s w V)) :
    DiskRegular h (signedField u s w U ∘ deform u) (signedField u s w V ∘ deform u) := by
  rw [trim_field hs U,trim_field hs V] at hv
  obtain ⟨v,⟨hf,hg⟩,hv⟩ := hv
  obtain ⟨z,hz⟩ := (realize_iff r _).mpr hv
  have hz₁ : represent r z.1 = (v.1 : Field) := (congrArg Prod.fst hz).trans (zero_rep v.1)
  have hz₂ : represent r z.2 = (v.2 : Field) := (congrArg Prod.snd hz).trans (zero_rep v.2)
  refine ⟨z,?_⟩
  filter_upwards [sobolevEmbed_ae h _ _ hz₁,sobolevEmbed_ae h _ _ hz₂,hf,hg] with p ha hb hc hd
  intro hp
  rw [← ha,← hb,hc,hd]
  have he : (xy p).1^2+(xy p).2^2 ≤ 4 := by
    change (xy p).1^2+(xy p).2^2 ≤ 2^2 at hp
    linarith
  simp only [localized,diskCutoff_one he,one_mul,deform,trim_disk u hp,Function.comp_apply,true_and]

end Dust.Spectral
