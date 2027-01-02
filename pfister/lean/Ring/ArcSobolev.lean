import Ring.ArcCartesian

noncomputable section
open Dust.Finite
open scoped ContDiff
namespace Dust.Spectral
variable {a : ℝ}

/-- Pointwise realization as a real-valued Sobolev representative on the entire plane. -/
def PlaneValue (h : 1 < a) (f : XY → ℝ) : Prop :=
  ∃ v : Coeff, ∀ x : XY, sobolevEmbed h v (Finite.xy.symm x) = (f x : ℂ)

theorem plane_smooth (h : 1 < a) {f : XY → ℝ}
    (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) : PlaneValue h f := by
  let g := Complex.ofRealCLM ∘ f ∘ Finite.xy
  have hg : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp (hf.comp Finite.xy.contDiff)
  have hc : HasCompactSupport g := by
    apply HasCompactSupport.of_support_subset_isCompact
      (hk.isCompact.image Finite.xy.symm.continuous)
    intro p hp
    refine ⟨Finite.xy p,subset_tsupport f ?_,Finite.xy.symm_apply_apply p⟩
    intro he
    apply hp
    simp [g,he]
  obtain ⟨v,hv⟩ := smooth_coord h hg hc
  exact ⟨v,fun x => by simp [hv,g]⟩

theorem plane_glue (h : 1 < a) (v : DiskH h) {χ g : XY → ℝ}
    (hc : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ)
    (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) :
    PlaneValue h (fun x => χ x * diskValue h v x + g x) := by
  obtain ⟨c,hc'⟩ := plane_smooth h hc hk
  obtain ⟨b,hb⟩ := plane_smooth h hg hs
  refine ⟨strongMul h c (extendH h v) + b,fun x => ?_⟩
  have hv : sobolevEmbed h (extendH h v) (Finite.xy.symm x) = (diskValue h v x : ℂ) :=
    Complex.ext rfl (v.val.property _)
  simp only [map_add,add_apply,strongMul_apply,
    hc',hv,hb,Complex.ofReal_add,Complex.ofReal_mul]

end Dust.Spectral
