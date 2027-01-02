import Ring.WeightedSource
import Ring.SpatialColumn

noncomputable section
open MeasureTheory
namespace Dust.Spectral.Spatial
variable {s t : ℝ}

private theorem weighted_lower_value (ht : 3/2 < t) (h : t ≤ s) (a : Coeff) (p : Domain) :
    sobolevEmbed ht (lower h a) p = sobolevEmbed (ht.trans_le h) a p := by
  obtain ⟨f,hf,he⟩ := sobolevEmbed_represents (ht.trans_le h) a
  have ha := sobolevEmbed_ae ht _ f ((lower_spec h a).trans hf)
  exact congrFun (Measure.eq_of_ae_eq (ha.symm.trans he)
    (sobolevEmbed ht _).continuous (sobolevEmbed _ a).continuous) p

private theorem weighted_lower_rows (h : t ≤ s) :
    ∃ T : Shells →L[ℝ] Shells, ∀ a j, T a j = lower h (a j) :=
  bounded_rows (fun j => (lower h).comp (BoundedContinuousFunction.evalCLM ℝ j))
    ‖lower h‖ (norm_nonneg (lower h)) (fun a j =>
      ((lower h).le_opNorm (a j)).trans
        (mul_le_mul_of_nonneg_left (a.norm_coe_le_norm j) (norm_nonneg (lower h))))

private def lowSrc (hs : 3/2 < s-1) (ht : 3/2 < t-1) (h : t ≤ s) :
    sourceSpace hs →L[ℝ] sourceSpace ht := by
  let H := sub_le_sub_right h 1
  exact {
    toFun := fun x => ⟨(x.val.1, lower H x.val.2),fun p =>
      (weighted_lower_value ht H x.val.2 p).trans (x.property p)⟩
    map_add' := fun x y => Subtype.ext (Prod.ext rfl (map_add (lower H) x.val.2 y.val.2))
    map_smul' := fun c x => Subtype.ext (Prod.ext rfl (map_smul (lower H) c x.val.2))
    cont := (continuous_subtypeVal.fst.prodMk
      ((lower H).continuous.comp continuous_subtypeVal.snd)).subtype_mk _
  }

/-- Lower the global coefficient and each shell without changing the source amplitude. -/
def lowerWeighted (hs : 3/2 < s-1) (ht : 3/2 < t-1) (h : t ≤ s) (r : ℝ) :
    weightedSource hs r →L[ℝ] weightedSource ht r := by
  let H := sub_le_sub_right h 1
  let T := (weighted_lower_rows H).choose
  let L := lowSrc hs ht h
  let B := fun b : weightedSource hs r => (L b.val.1, T b.val.2)
  have hB : ∀ b, B b ∈ weightedSource ht r := by
    intro b
    change sourcePair ht (B b) ∈ shellSpace ht 4 r
    intro j p hl hu
    change sobolevEmbed ht (T b.val.2 j) p =
      (dyad r j)^4 • sobolevEmbed ht (lower H b.val.1.val.2) (dyad r j • p)
    have he : T b.val.2 j = lower H (b.val.2 j) := (weighted_lower_rows H).choose_spec _ _
    rw [he,weighted_lower_value ht H,weighted_lower_value ht H]
    have hb : sourcePair hs b.val ∈ shellSpace hs 4 r := b.property
    exact hb j p hl hu
  exact {
    toFun := fun b => ⟨B b, hB b⟩
    map_add' := fun x y => Subtype.ext (Prod.ext (map_add L x.val.1 y.val.1)
      (map_add T x.val.2 y.val.2))
    map_smul' := fun c x => Subtype.ext (Prod.ext (map_smul L c x.val.1)
      (map_smul T c x.val.2))
    cont := ((L.continuous.comp continuous_subtypeVal.fst).prodMk
      (T.continuous.comp continuous_subtypeVal.snd)).subtype_mk hB
  }

theorem lowerWeighted_amp (hs : 3/2 < s-1) (ht : 3/2 < t-1) (h : t ≤ s) (r : ℝ)
    (b : weightedSource hs r) :
    amplitude ht r (lowerWeighted hs ht h r b) = amplitude hs r b := by
  rcases b with ⟨⟨⟨⟨a,x⟩,h₁⟩,y⟩,h₂⟩
  exact Eq.refl a

end Dust.Spectral.Spatial
